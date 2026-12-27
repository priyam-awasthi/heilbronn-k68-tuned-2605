/- Copyright (c) 2026 Alex "pumpkinhe4d" Lipkinz with OpenAI Codex.
   Licensed under Apache-2.0. See LICENSE and NOTICE. -/
import Submission.GiraudinRay
import Submission.GiraudinProductMarginals

/-! A bound on the mass of one projected point, uniform in the shared
environment. A common ray fixes the first 67 random digits for each label. -/

namespace Heilbronn.Giraudin
noncomputable section

open OAI.Problem355 IntegerSampling ConditionalSamples
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

def rayRate (h q L : ℕ) : ℝ :=
  16000 * (h : ℝ)^2 / ((q : ℝ)^2 * (L : ℝ)^2)

/-- Gain from the first 67 digits, each of width M. The slab law now uses
a fixed height of two, independently of the main modulus. -/
def digitRayRate (r h q L : ℕ) : ℝ := rayRate 1 q L / (giraudinRowWidth r : ℝ)^67

/-- A fixed main residue and a fixed auxiliary outcome. Only two
auxiliary residues can occur above a point, with at most L lifts each.
The half-height H of the slab is independent of the main modulus h. -/
theorem ray_column_bound {h q L H : ℕ} [NeZero h] [Fact q.Prime]
    (hc : h.Coprime q) (hL : 0 < L)
    (aux : AuxiliarySampling.Law q (2 * H)) (ω : aux.Outcome)
    (a : Fin 3 → ZMod h) (P : ℝ × ℝ) :
    (∑ y : SampleBox (L * (h * q)),
      if project y = P then columnLaw h q L _ a (aux.sets ω) aux.size y else 0)
      ≤ rayRate H q L := by
  classical
  let S := Finset.univ.filter (fun y : SampleBox (L * (h * q)) =>
    project y = P ∧ residue h y = a ∧ residue q y ∈ aux.sets ω)
  have hcS : (S.card : ℝ) ≤ 2 * (L : ℝ) := by
    have hc' : S.card ≤ 2 * L :=
      project_fiber_card_le hc hL P a (aux.sets ω) (aux.isCap ω) (aux.zero_not_mem ω)
    exact_mod_cast hc'
  have hs : (0 : ℝ) < aux.size := by exact_mod_cast aux.size_pos
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hl : (0 : ℝ) < L := by exact_mod_cast hL
  have hd : (q : ℝ)^2 ≤ 8000 * (H : ℝ)^2 * (aux.size : ℝ) := by
    have hd' : q^2 ≤ 8000 * H^2 * aux.size := by
      calc
        q^2 ≤ 2000 * (2 * H)^2 * aux.size := aux.size_lower
        _ = _ := by ring
    exact_mod_cast hd'
  calc
    _ = ∑ _y ∈ S, 1 / ((aux.size : ℝ) * (L : ℝ)^3) := by
      unfold S
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      unfold columnLaw LiftingProbability.conditionalColumnMass
      by_cases hy : project y = P <;> by_cases ha : residue h y = a <;>
        by_cases hv : residue q y ∈ aux.sets ω <;> simp [hy, ha, hv]
    _ = (S.card : ℝ) * (1 / ((aux.size : ℝ) * (L : ℝ)^3)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (L : ℝ)) * (1 / ((aux.size : ℝ) * (L : ℝ)^3)) :=
      mul_le_mul_of_nonneg_right hcS (by positivity)
    _ = 2 / ((aux.size : ℝ) * (L : ℝ)^2) := by field_simp <;> ring
    _ ≤ rayRate H q L := by
      unfold rayRate
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ ≤ 2 * ((8000 * (H : ℝ)^2 * (aux.size : ℝ)) * (L : ℝ)^2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by positivity))
            (by norm_num)
        _ = _ := by ring

/-- Only latent states compatible with the given ray need to be counted. -/
theorem ray_supported_mixture_bound {A X : Type*} [Fintype A] [Fintype X]
    (w : A → ℝ) (ν : A → X → ℝ) (f : X → ℝ × ℝ) (P : ℝ × ℝ) (B : ℝ)
    (s : Finset A) (hw0 : ∀ a, 0 ≤ w a)
    (hf : ∀ a, (∑ y, if f y = P then ν a y else 0) ≤ B)
    (hs : ∀ a, a ∉ s → ∀ y, f y = P → ν a y = 0) :
    (∑ y, if f y = P then mixtureWeight w ν y else 0) ≤ (∑ a ∈ s, w a) * B := by
  classical
  calc
    _ = ∑ y, ∑ a, w a * (if f y = P then ν a y else 0) := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : f y = P <;> simp [hy, mixtureWeight]
    _ = ∑ a, w a * ∑ y, if f y = P then ν a y else 0 := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = ∑ a ∈ s, w a * ∑ y, if f y = P then ν a y else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ s)
      intro a _ ha
      refine mul_eq_zero.mpr (Or.inr ?_)
      apply Finset.sum_eq_zero
      intro y _
      by_cases hy : f y = P
      · rw [if_pos hy, hs a ha y hy]
      · rw [if_neg hy]
    _ ≤ ∑ a ∈ s, w a * B := Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (hf a) (hw0 a)
    _ = _ := by rw [Finset.sum_mul]


/-- Draw two independent columns after the environment is fixed. -/
theorem ray_two_bound {X : Type*} [Fintype X] (p : X → ℝ)
    (f : X → ℝ × ℝ) (B : ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1)
    (hf : ∀ P, (∑ y, if f y = P then p y else 0) ≤ B) :
    (∑ z : Fin 2 → X, productWeight p z *
        (if f (z 0) = f (z 1) then 1 else 0)) ≤ B := by
  classical
  calc
    _ = ∑ z : X × X, p z.1 * (if f z.2 = f z.1 then p z.2 else 0) := by
      apply Fintype.sum_equiv (finTwoArrowEquiv X)
      intro z
      simp only [productWeight, Fin.prod_univ_two]
      change (p (z 0) * p (z 1)) * (if f (z 0) = f (z 1) then 1 else 0) =
        p (z 0) * (if f (z 1) = f (z 0) then p (z 1) else 0)
      by_cases he : f (z 0) = f (z 1)
      · rw [if_pos he, if_pos he.symm, mul_one]
      · simp only [if_neg he, if_neg (Ne.symm he), mul_zero]
    _ = ∑ x, p x * ∑ y, if f y = f x then p y else 0 := by
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
    _ ≤ ∑ x, p x * B := Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hf (f x)) (hp0 x)
    _ = B := by rw [← Finset.sum_mul, hp, one_mul]

end
end Heilbronn.Giraudin

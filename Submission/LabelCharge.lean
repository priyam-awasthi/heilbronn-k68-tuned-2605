/- Copyright (c) 2026 Alex "pumpkinhe4d" Lipkinz with OpenAI Codex.
   Licensed under Apache-2.0. See LICENSE and NOTICE. -/
import Submission.GiraudinLabelProbability

namespace Heilbronn.Giraudin

/-- Only triples of identical labels can incur the full cost r³.
In the repeated-pair moment, using the identity map makes each fibre
a singleton. The resulting bound 8/r³ fits the existing 33/r³ budget. -/
theorem label_charge_le {r : ℕ} [Fact r.Prime] (hr : 5 ≤ r)
    (f : NonzeroGaloisField3 r → NonzeroGaloisField3 r → NonzeroGaloisField3 r → ℝ)
    (hzero : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → f a b c = 0)
    (hbound : ∀ a b c, f a b c ≤ (r : ℝ)^3)
    (hsmall : ∀ a b c, (a = b ∨ a = c ∨ b = c) → ¬ (a = b ∧ a = c) → f a b c ≤ 1) :
    (∑ a, ∑ b, ∑ c, f a b c) / (Fintype.card (NonzeroGaloisField3 r) : ℝ)^3 ≤
      33 / (r : ℝ)^3 := by
  classical
  let Λ := NonzeroGaloisField3 r
  let n : ℝ := Fintype.card (NonzeroGaloisField3 r)
  have hn : n = (r : ℝ)^3 - 1 := by
    unfold n
    rw [nonzero_galoisField3_card, Nat.cast_sub (Nat.one_le_pow 3 r (by omega)),
      Nat.cast_pow, Nat.cast_one]
  have hnpos : 0 < n := by
    unfold n
    exact_mod_cast Fintype.card_pos
  have hfiber (a : Λ) : @Fintype.card {b : Λ // a = b}
      (Subtype.fintype (fun b : Λ => a = b)) ≤ 1 := by
    letI : Fintype {b : Λ // a = b} := Subtype.fintype (fun b : Λ => a = b)
    let j : {b : Λ // a = b} → Fin 1 := fun _ => 0
    have hj : Function.Injective j := by
      intro b c _
      exact Subtype.ext (b.property.symm.trans c.property)
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective j hj
  have hall (a b c : Λ) : f a b c ≤ 1 + n := by
    rw [hn]
    linarith only [hbound a b c]
  have hrest (a b c : Λ) (hne : ¬ (a = b ∧ a = c)) : f a b c ≤ 1 := by
    by_cases h : a = b ∨ a = c ∨ b = c
    · exact hsmall a b c h hne
    · have hab : a ≠ b := fun he => h (Or.inl he)
      have hac : a ≠ c := fun he => h (Or.inr (Or.inl he))
      have hbc : b ≠ c := fun he => h (Or.inr (Or.inr he))
      rw [hzero a b c hab hac hbc]
      exact zero_le_one
  refine (repeated_label_average_le_of_fiber_moment (fun a : Λ => a) f 1 n 1
    zero_le_one hnpos.le hfiber hzero hall hrest).trans ?_
  change 3 * (1 + n * ((1 : ℕ) : ℝ) / n) / n ≤ 33 / (r : ℝ)^3
  calc
    _ = 2 * (3 / n) := by
      rw [Nat.cast_one, mul_one, div_self hnpos.ne']
      ring
    _ ≤ 2 * (4 / (r : ℝ)^3) := by
      rw [hn]
      exact mul_le_mul_of_nonneg_left (three_over_field_nonzero_card_le (r := r)
        (by omega)) (by norm_num)
    _ = 8 / (r : ℝ)^3 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)

end Heilbronn.Giraudin

#print axioms Heilbronn.Giraudin.label_charge_le

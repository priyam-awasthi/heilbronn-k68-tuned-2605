/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- Modified by Alex "pumpkinhe4d" Lipkinz with OpenAI Codex.
   Specialize the full-prefix and label-split theorem at k = 68. -/
/- Modified 2026 (K68-Tuned): digit-width tuning δ = 2/67 (M ≍ r^(199/67))
   with three-coordinate φ stratification raises the open limit to 4/2605. -/
import Submission.GiraudinFamily

/-- An explicit rational below the open limit `4/2605`. -/
theorem Race.bound :
    BigOSpeedrun.HeilbronnTriangle.Bound ((4000000000000 : ℚ) / 2605000000000001) :=
  Heilbronn.Giraudin.giraudin_bound_of_lt _ (by norm_num) (by norm_num)

/-- Compare the verified progression including K68 (`4000000000000/2615000000000001`). -/
theorem Race.saving_improves :
    (4611686018427387904 : ℚ) / 714254471769520018650107 < 4 / 619517 ∧
    (4 : ℚ) / 619517 < 4 / 8312 ∧
    (4 : ℚ) / 8312 < 4000000000000 / 8303000000000001 ∧
    (4000000000000 : ℚ) / 8303000000000001 < 4000000000000 / 3323000000000001 ∧
    (4000000000000 : ℚ) / 3323000000000001 < 4 / 3323 ∧
    (4 : ℚ) / 3323 < 2000000000000 / 1351000000000001 ∧
    (2000000000000 : ℚ) / 1351000000000001 < 4 / 2702 ∧
    (4 : ℚ) / 2702 < 4000000000000 / 2693000000000001 ∧
    (4000000000000 : ℚ) / 2693000000000001 < 4 / 2693 ∧
    (4 : ℚ) / 2693 < 4000000000000 / 2615000000000001 ∧
    (4000000000000 : ℚ) / 2615000000000001 < 4 / 2615 ∧
    (4 : ℚ) / 2615 < 4000000000000 / 2605000000000001 ∧
    (4000000000000 : ℚ) / 2605000000000001 < 4 / 2605 := by
  norm_num

#print axioms Race.bound
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

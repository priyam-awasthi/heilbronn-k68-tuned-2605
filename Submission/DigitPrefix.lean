/- Copyright (c) 2026 Alex "pumpkinhe4d" Lipkinz with OpenAI Codex.
   Licensed under Apache-2.0. See LICENSE and NOTICE.
   Uses Max Petersen's sampling law and digit recovery lemmas. -/
import Submission.GiraudinBadLifts

/-! Digit recovery at a fixed column of the sampled integer source.
The modulus b^67 determines the first 67 choices. Keeping just the final
choice makes this recovery injective, for any values in the other columns. -/
namespace Heilbronn.Giraudin

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

private def paddedChoice {M : ℕ} (u : Fin 68 → Fin M) (a : ℕ) : Fin M :=
  if ha : a < 68 then u ⟨a, ha⟩ else u 67

private theorem sample_third_expansion {r b M : ℕ} [Fact r.Prime]
    (x : Fin 3 → GaloisField r 3) (i : Fin 3) (u : Fin 3 → Fin 68 → Fin M) :
    (giraudinSampleIntegerMatrix x ((r : ℤ) * b) u 2 i : ZMod (b ^ 67)) =
      ((∑ a ∈ Finset.range 68,
        sourceThirdDigit x i a (paddedChoice (u i) a) * ((r : ℤ) * b) ^ a : ℤ) :
          ZMod (b ^ 67)) := by
  change giraudinResidueMatrix (q := b ^ 67) x ((r : ℤ) * b)
    (u 0) (fun j => u j.succ) 2 i = _
  rw [giraudinResidueMatrix_apply, giraudinJoinFirst_of_split u]
  apply congrArg (fun z : ℤ => (z : ZMod (b ^ 67)))
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a < 68 := Finset.mem_range.mp ha
  simp [giraudinSampleDigits, paddedChoice, ha']

/-- The third residue in a column depends only on that column's choices. -/
theorem sample_third_eq_of_row_eq {r b M : ℕ} [Fact r.Prime] [Fact b.Prime]
    (x : Fin 3 → GaloisField r 3) (i : Fin 3) (u v : Fin 3 → Fin 68 → Fin M)
    (hu : u i = v i) :
    (giraudinSampleIntegerMatrix x ((r : ℤ) * b) u 2 i : ZMod (b ^ 67)) =
      (giraudinSampleIntegerMatrix x ((r : ℤ) * b) v 2 i : ZMod (b ^ 67)) := by
  rw [sample_third_expansion x i u, sample_third_expansion x i v, hu]

/-- At fixed labels, a prescribed third residue and last choice determine
the complete string in column i. No constraint is imposed on the other columns. -/
theorem sample_third_eq_of_last {r b M : ℕ} [Fact r.Prime] [Fact b.Prime]
    (x : Fin 3 → GaloisField r 3) (i : Fin 3) (hwidth : r * M < b)
    (u v : Fin 3 → Fin 68 → Fin M)
    (he : (giraudinSampleIntegerMatrix x ((r : ℤ) * b) u 2 i : ZMod (b ^ 67)) =
          (giraudinSampleIntegerMatrix x ((r : ℤ) * b) v 2 i : ZMod (b ^ 67)))
    (hlast : u i 67 = v i 67) : u i = v i := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (u i 0).isLt
  rw [sample_third_expansion x i u, sample_third_expansion x i v] at he
  have hmod := (ZMod.intCast_eq_intCast_iff _ _ (b ^ 67)).mp he
  have hprefix := sourceThirdDigit_sample_prefix_injective
    (x := x) (label := i) (hjk := (by decide : 67 ≤ 68)) hM hwidth
    (paddedChoice (u i)) (paddedChoice (v i))
    (∑ a ∈ Finset.range 68,
      sourceThirdDigit x i a (paddedChoice (u i) a) * ((r : ℤ) * b) ^ a)
    (Int.ModEq.refl _) (by simpa only [Nat.cast_pow] using hmod.symm)
  funext j
  by_cases hj : j.val < 67
  · have hs := hprefix j.val hj
    simpa [paddedChoice, j.isLt] using hs
  · have hlast' : j = 67 := by
      apply Fin.ext
      change j.val = 67
      omega
    rw [hlast']
    exact hlast

end

end Heilbronn.Giraudin

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- Modified by Alex "pumpkinhe4d" Lipkinz with OpenAI Codex.
   Recover the final Frobenius factor by the determinant alternation. -/
import Submission.CompositeDeterminant
import Submission.EncodingIdentity

namespace Heilbronn.Encoding

/-- Invert the second Frobenius conjugate of a cubic-field label. -/
noncomputable def galoisField3Relabel (p : ℕ) [Fact p.Prime] (x : GaloisField p 3) :
    GaloisField p 3 := (x ^ (Nat.card (ZMod p) ^ 2))⁻¹

theorem galoisField3Relabel_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (galoisField3Relabel p) := by
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p 3)
  have hσ (x : GaloisField p 3) : σ x = x ^ Fintype.card (ZMod p) := rfl
  have hσ₂ (x : GaloisField p 3) :
      galoisField3Relabel p x = (σ (σ x))⁻¹ := by
    rw [galoisField3Relabel, Nat.card_eq_fintype_card, pow_two, pow_mul, hσ, hσ]
  intro x y h
  rw [hσ₂, hσ₂] at h
  have h' := congrArg (fun z : GaloisField p 3 => z⁻¹) h
  apply σ.injective
  apply σ.injective
  simpa only [inv_inv] using h'

/-- The first coordinate after the injective relabeling. -/
noncomputable def galoisField3Phi (p : ℕ) [Fact p.Prime] (x : GaloisField p 3) : ZMod p :=
  (galoisField3Basis p).repr (galoisField3Relabel p x) 0

/-- At height zero the middle row has labels (2,2,1), contributing the
squared norm times the first coordinate of the relabeled field element. -/
theorem galoisField3_middle_digit_coordinate_zero (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) :
    (galoisField3Basis p).repr
      (x ^ (2 + 2 * Nat.card (ZMod p) + Nat.card (ZMod p) ^ 2)) 0 =
      galoisField3Phi p x * Algebra.norm (ZMod p) x ^ 2 := by
  have hpower : x ^ (2 + 2 * Nat.card (ZMod p) + Nat.card (ZMod p) ^ 2) =
      (Algebra.norm (ZMod p) x ^ 2) • galoisField3Relabel p x := by
    rw [Algebra.smul_def, galoisField3_norm_sq_digit_exponent, galoisField3Relabel]
    by_cases hx : x = 0
    · subst x
      simp [pow_add]
    · have he : 2 + 2 * Nat.card (ZMod p) + 2 * Nat.card (ZMod p) ^ 2 =
          (2 + 2 * Nat.card (ZMod p) + Nat.card (ZMod p) ^ 2) +
            Nat.card (ZMod p) ^ 2 := by ring
      rw [he, pow_add x (2 + 2 * Nat.card (ZMod p) + Nat.card (ZMod p) ^ 2)
          (Nat.card (ZMod p) ^ 2),
        mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx), mul_one]
  rw [galoisField3Phi, hpower, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

/-- Control matrix retaining the first two constant coefficients. The unused
third entry is set to zero here, even when the polynomial has a nonzero constant. -/
noncomputable def galoisField3ZeroPositionEntry (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) (i : Fin 3) : ZMod p :=
  if i = 0 then Algebra.norm (ZMod p) x ^ 2 else
  if i = 1 then galoisField3Phi p x * Algebra.norm (ZMod p) x ^ 2 else 0

/-- The first entry is the actual coordinate of the top-label digit power. -/
theorem galoisField3_zero_entry_is_source_coordinate (p : ℕ) [Fact p.Prime]
    (x : GaloisField p 3) :
    galoisField3ZeroPositionEntry p x 0 =
      (galoisField3Basis p).repr
        (x ^ (2 + 2 * Nat.card (ZMod p) + 2 * Nat.card (ZMod p) ^ 2)) 0 := by
  simpa [galoisField3ZeroPositionEntry, Nat.card_zmod] using
    (galoisField3_top_digit_coordinate_zero p x).symm

theorem galoisField3_last_entry_zero (p : ℕ) [Fact p.Prime] (x : GaloisField p 3) :
    galoisField3ZeroPositionEntry p x 2 = 0 := by
  simp [galoisField3ZeroPositionEntry]

/-- The control matrix pads its unused third row with zeros. -/
noncomputable def galoisField3ZeroPositionMatrix (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) : Matrix (Fin 3) (Fin 3) (ZMod p) :=
  fun i j => galoisField3ZeroPositionEntry p (x j) i

theorem galoisField3_zero_position_matrix_eq (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) :
    galoisField3ZeroPositionMatrix p x =
      CompositeWindow.zeroPositionMatrix
        (fun j => Algebra.norm (ZMod p) (x j) ^ 2)
        (fun j => galoisField3Phi p (x j))
        (0 : ZMod p) := by
  ext i j
  fin_cases i <;>
    simp [galoisField3ZeroPositionMatrix, galoisField3ZeroPositionEntry,
      galoisField3Phi, CompositeWindow.zeroPositionMatrix]

theorem galoisField3_zero_position_det (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) :
    (galoisField3ZeroPositionMatrix p x).det = 0 := by
  rw [galoisField3_zero_position_matrix_eq]
  exact CompositeWindow.zero_position_matrix_det _ _ _

/-- When all three labels share the relabeled first power-basis coordinate,
all two-by-two minors of the zero-position matrix vanish. -/
theorem galoisField3_zero_position_minor_eq (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3)
    (h01 : galoisField3Phi p (x 0) = galoisField3Phi p (x 1))
    (h02 : galoisField3Phi p (x 0) = galoisField3Phi p (x 2))
    (r s : Fin 3) (hrs : r ≠ s) (a b : Fin 3) (hab : a ≠ b) :
    galoisField3ZeroPositionMatrix p x r a *
      galoisField3ZeroPositionMatrix p x s b =
    galoisField3ZeroPositionMatrix p x r b *
      galoisField3ZeroPositionMatrix p x s a := by
  rw [galoisField3_zero_position_matrix_eq]
  unfold CompositeWindow.zeroPositionMatrix
  fin_cases r <;> fin_cases s <;> fin_cases a <;> fin_cases b <;>
    simp_all <;> ring

/-- Nonzero labels have nonzero squared field norm. -/
theorem galoisField3_nonzero_norm_sq (p : ℕ) [Fact p.Prime]
    {x : GaloisField p 3} (hx : x ≠ 0) :
    Algebra.norm (ZMod p) x ^ 2 ≠ 0 :=
  pow_ne_zero 2 (Algebra.norm_ne_zero_iff.mpr hx)

/-- A rank-one zero-position matrix with nonzero first-row entries forces
all its label coordinates to agree. -/
theorem galoisField3_zero_position_rank_one_phi_eq (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3)
    (hq : ∀ j, Algebra.norm (ZMod p) (x j) ^ 2 ≠ 0)
    (hminor : ∀ a b : Fin 3,
      galoisField3ZeroPositionMatrix p x 0 a *
        galoisField3ZeroPositionMatrix p x 1 b =
      galoisField3ZeroPositionMatrix p x 0 b *
        galoisField3ZeroPositionMatrix p x 1 a) :
    ∀ a b : Fin 3, galoisField3Phi p (x a) = galoisField3Phi p (x b) := by
  intro a b
  rw [galoisField3_zero_position_matrix_eq] at hminor
  have h := hminor a b
  simp only [CompositeWindow.zeroPositionMatrix] at h
  have hcancel :
      Algebra.norm (ZMod p) (x a) ^ 2 *
        Algebra.norm (ZMod p) (x b) ^ 2 * galoisField3Phi p (x b) =
      Algebra.norm (ZMod p) (x a) ^ 2 *
        Algebra.norm (ZMod p) (x b) ^ 2 * galoisField3Phi p (x a) := by
    calc
      _ = Algebra.norm (ZMod p) (x a) ^ 2 *
          (galoisField3Phi p (x b) * Algebra.norm (ZMod p) (x b) ^ 2) := by ring
      _ = Algebra.norm (ZMod p) (x b) ^ 2 *
          (galoisField3Phi p (x a) * Algebra.norm (ZMod p) (x a) ^ 2) := h
      _ = _ := by ring
  exact (mul_left_cancel₀ (mul_ne_zero (hq a) (hq b)) hcancel).symm

theorem galoisField3_zero_position_rank_one_phi_eq_of_nonzero
    (p : ℕ) [Fact p.Prime] (x : Fin 3 → GaloisField p 3)
    (hx : ∀ j, x j ≠ 0)
    (hminor : ∀ a b : Fin 3,
      galoisField3ZeroPositionMatrix p x 0 a *
        galoisField3ZeroPositionMatrix p x 1 b =
      galoisField3ZeroPositionMatrix p x 0 b *
        galoisField3ZeroPositionMatrix p x 1 a) :
    ∀ a b : Fin 3, galoisField3Phi p (x a) = galoisField3Phi p (x b) := by
  apply galoisField3_zero_position_rank_one_phi_eq p x _ hminor
  intro j
  exact galoisField3_nonzero_norm_sq p (hx j)

end Heilbronn.Encoding

#print axioms Heilbronn.Encoding.galoisField3Relabel_injective
#print axioms Heilbronn.Encoding.galoisField3_middle_digit_coordinate_zero

#print axioms Heilbronn.Encoding.galoisField3_zero_entry_is_source_coordinate
#print axioms Heilbronn.Encoding.galoisField3_last_entry_zero
#print axioms Heilbronn.Encoding.galoisField3_zero_position_matrix_eq
#print axioms Heilbronn.Encoding.galoisField3_zero_position_det
#print axioms Heilbronn.Encoding.galoisField3_zero_position_minor_eq
#print axioms Heilbronn.Encoding.galoisField3_zero_position_rank_one_phi_eq
#print axioms Heilbronn.Encoding.galoisField3_nonzero_norm_sq
#print axioms Heilbronn.Encoding.galoisField3_zero_position_rank_one_phi_eq_of_nonzero
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

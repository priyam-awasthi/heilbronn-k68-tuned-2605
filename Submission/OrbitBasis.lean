/- Copyright (c) 2026 Alex "pumpkinhe4d" Lipkinz with OpenAI Codex.
   Licensed under Apache-2.0. See LICENSE and NOTICE. -/
import Submission.GiraudinControlColumn

/-! The 27 three-digit monomials form eleven orbits under the
Frobenius map. The two control entries are zeroth coordinates
of the monomials of words 222 and 221. -/
namespace Heilbronn.Orbit

open Heilbronn.Encoding
noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

abbrev Word := Fin 3 × Fin 3 × Fin 3

/-- Frobenius rotates the last digit to the first position. -/
def rot (a : Word) : Word := (a.2.2, a.1, a.2.1)

/-- Use a product so that the three factors match the three Vandermondes. -/
def mono (p : ℕ) [Fact p.Prime] (x : GaloisField p 3) (a : Word) : GaloisField p 3 :=
  x ^ a.1.val * (x ^ Nat.card (ZMod p)) ^ a.2.1.val *
    (x ^ (Nat.card (ZMod p) ^ 2)) ^ a.2.2.val

theorem mono_pow (p : ℕ) [Fact p.Prime] (x : GaloisField p 3) (a : Word) :
    mono p x a =
      x ^ (a.1.val + a.2.1.val * Nat.card (ZMod p) +
        a.2.2.val * Nat.card (ZMod p) ^ 2) := by
  unfold mono
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  rw [Nat.mul_comm (Nat.card (ZMod p)) a.2.1.val,
    Nat.mul_comm (Nat.card (ZMod p) ^ 2) a.2.2.val]

theorem mono_rot (p : ℕ) [Fact p.Prime] (x : GaloisField p 3) (a : Word) :
    mono p x (rot a) = mono p x a ^ Nat.card (ZMod p) := by
  let q := Nat.card (ZMod p)
  have hc : x ^ (q ^ 3) = x := by
    letI : Fintype (GaloisField p 3) := Fintype.ofFinite _
    rw [show q = p by simp [q, Nat.card_zmod],
      ← (galoisField3_parameters p).2, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  have he : (a.1.val + a.2.1.val * q + a.2.2.val * q ^ 2) * q =
      a.1.val * q + a.2.1.val * q ^ 2 + q ^ 3 * a.2.2.val := by ring
  rw [mono_pow, mono_pow, ← pow_mul, he,
    pow_add x (a.1.val * q + a.2.1.val * q ^ 2) (q ^ 3 * a.2.2.val),
    pow_mul x (q ^ 3), hc, mul_comm _ (x ^ a.2.2.val), ← pow_add]
  simp only [rot, q, Nat.add_assoc]

theorem mono_rot_rot (p : ℕ) [Fact p.Prime] (x : GaloisField p 3) (a : Word) :
    mono p x (rot (rot a)) = mono p x a ^ (Nat.card (ZMod p) ^ 2) := by
  rw [mono_rot, mono_rot, ← pow_mul, pow_two]

/-- The first two multiplier rows use power-basis coordinates. -/
def base (p : ℕ) [Fact p.Prime] (x : GaloisField p 3)
    (a : Word) (i : Fin 3) : ZMod p := (galoisField3Basis p).repr (mono p x a) i

theorem coord_norm_sq (p : ℕ) [Fact p.Prime] (x : GaloisField p 3) :
    base p x (2, 2, 2) 0 = Algebra.norm (ZMod p) x ^ 2 := by
  rw [base, mono_pow]
  exact galoisField3_top_digit_coordinate_zero p x

theorem coord_control (p : ℕ) [Fact p.Prime] (x : GaloisField p 3) :
    base p x (2, 2, 1) 0 = galoisField3Phi p x * Algebra.norm (ZMod p) x ^ 2 := by
  rw [base, mono_pow]
  change (galoisField3Basis p).repr
    (x ^ (2 + 2 * Nat.card (ZMod p) + 1 * Nat.card (ZMod p) ^ 2)) 0 = _
  rw [one_mul]
  exact galoisField3_middle_digit_coordinate_zero p x

end

#print axioms mono_rot
#print axioms coord_control
#print axioms coord_norm_sq

end Heilbronn.Orbit

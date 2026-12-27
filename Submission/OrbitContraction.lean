/- Copyright (c) 2026 Alex "pumpkinhe4d" Lipkinz with OpenAI Codex.
   Licensed under Apache-2.0. See LICENSE and NOTICE. -/
import Submission.TraceExpansion

/-! Summing the selected coordinates of the three rows recovers the
trace of the determinant attached to one oriented Frobenius orbit. -/
namespace Heilbronn.Orbit

open Heilbronn.Encoding
noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

/-- Put the squared norm in the last coordinate of the first power block.
The third row will carry the inverse factor inside its trace. -/
def twist (p : ℕ) [Fact p.Prime] : GaloisField p 3 :=
  galoisField3Basis p (2 : Fin 3)

theorem twist_ne_zero (p : ℕ) [Fact p.Prime] : twist p ≠ 0 := by
  have ht : (galoisField3Basis p).repr (twist p) 2 = 1 := by
    rw [twist, Module.Basis.repr_self, Finsupp.single_eq_same]
  intro hz
  rw [hz, map_zero, Finsupp.zero_apply] at ht
  exact zero_ne_one ht

def shiftedBase (p : ℕ) [Fact p.Prime] (x : GaloisField p 3)
    (a : Word) (i : Fin 3) : ZMod p :=
  (galoisField3Basis p).repr (mono p x a * twist p) i

theorem shiftedBase_norm (p : ℕ) [Fact p.Prime] (x : GaloisField p 3) (i : Fin 3) :
    shiftedBase p x (2,2,2) i =
      if i = 2 then Algebra.norm (ZMod p) x ^ 2 else 0 := by
  have h : mono p x (2,2,2) =
      algebraMap (ZMod p) (GaloisField p 3) (Algebra.norm (ZMod p) x ^ 2) := by
    rw [mono_pow]
    exact (galoisField3_norm_sq_digit_exponent p x).symm
  rw [shiftedBase, h, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul,
    twist, Module.Basis.repr_self]
  by_cases hi : i = 2
  · rw [hi, if_pos (rfl : (2 : Fin 3) = 2), Finsupp.single_eq_same, mul_one]
  · rw [if_neg hi, Finsupp.single_eq_of_ne hi, mul_zero]

/-- The sign and orbit multiplicity are included in the third row. -/
def third (p : ℕ) [Fact p.Prime] (x : GaloisField p 3) (e : Edge) (s : Fin 5) : ZMod p :=
  (e.sgn : ZMod p) *
    Algebra.trace (ZMod p) (GaloisField p 3)
      ((galoisField3PowerBasis p).gen ^ s.val * (mono p x e.c * (twist p)⁻¹))

private theorem edge_product (p : ℕ) [Fact p.Prime] (x y z : GaloisField p 3) (e : Edge) :
    (∑ s : Fin 5, ∑ j : Fin 3, ∑ i : Fin 3,
      if i.val + j.val = s.val then
        shiftedBase p x e.a i * base p y e.b j * third p z e s else 0) =
      Algebra.trace (ZMod p) (GaloisField p 3)
        ((e.sgn : GaloisField p 3) * (mono p x e.a * mono p y e.b * mono p z e.c)) := by
  have he (v : GaloisField p 3) :
      Algebra.trace (ZMod p) (GaloisField p 3) ((e.sgn : GaloisField p 3) * v) =
        (e.sgn : ZMod p) * Algebra.trace (ZMod p) (GaloisField p 3) v := by
    rw [mul_comm (e.sgn : GaloisField p 3) v]
    simpa only [map_intCast] using trace_mul_algebraMap (e.sgn : ZMod p) v
  have hmove : (mono p x e.a * twist p) * mono p y e.b *
        (mono p z e.c * (twist p)⁻¹) = mono p x e.a * mono p y e.b * mono p z e.c := by
    calc
      _ = (mono p x e.a * mono p y e.b * mono p z e.c) * (twist p * (twist p)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (twist_ne_zero p), mul_one]
  rw [he, ← hmove, ← galoisField3_source_trace_indexed_convolution]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i.val + j.val = s.val
  · simp only [shiftedBase, base, third, if_pos h]
    ring
  · simp [h]

private theorem det3_six {R : Type*} [CommRing R] (u v w : Fin 3 → R) :
    det3 u v w =
      u 0 * v 1 * w 2 + u 1 * v 2 * w 0 + u 2 * v 0 * w 1 -
      u 2 * v 1 * w 0 - u 1 * v 0 * w 2 - u 0 * v 2 * w 1 := by
  simp [det3, Matrix.det_fin_three, Matrix.of_apply] <;> ring

private theorem det3_cond {R : Type*} [CommRing R] (P : Prop) [Decidable P]
    (u v w : Fin 3 → R) :
    (if P then det3 u v w else 0) =
      (if P then u 0 * v 1 * w 2 else 0) + (if P then u 1 * v 2 * w 0 else 0) +
      (if P then u 2 * v 0 * w 1 else 0) - (if P then u 2 * v 1 * w 0 else 0) -
      (if P then u 1 * v 0 * w 2 else 0) - (if P then u 0 * v 2 * w 1 else 0) := by
  by_cases h : P <;> simp [h, det3_six]

/-- Contract the five trace positions and both sets of power coordinates.
The result is a single signed determinant under the field trace. -/
theorem edge_contraction (p : ℕ) [Fact p.Prime] (x : Fin 3 → GaloisField p 3)
    (e : Edge) :
    (∑ s : Fin 5, ∑ j : Fin 3, ∑ i : Fin 3,
      if i.val + j.val = s.val then
        det3 (fun t => shiftedBase p (x t) e.a i) (fun t => base p (x t) e.b j)
          (fun t => third p (x t) e s)
      else 0) =
      Algebra.trace (ZMod p) (GaloisField p 3)
        (edgeTerm (fun a t => mono p (x t) a) e) := by
  simp only [det3_cond, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [edgeTerm, det3_six, mul_add, mul_sub, map_add, map_sub, edge_product]

end

#print axioms edge_contraction

end Heilbronn.Orbit

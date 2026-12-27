/- Copyright (c) 2026 Alex "pumpkinhe4d" Lipkinz with OpenAI Codex.
   Licensed under Apache-2.0. See LICENSE and NOTICE. -/
import Submission.OrbitBasis

/-! The three Frobenius conjugates of a Vandermonde determinant have a
product with 216 signed monomials. Each group of six obtained by permuting
the columns gives one determinant of three words. The ordering of the rows
within each determinant is chosen to shorten the polynomial encoding. -/

namespace Heilbronn.Orbit

open Heilbronn.Encoding
noncomputable section

set_option maxHeartbeats 3500000
set_option maxRecDepth 10000

/-- An ordered triple of exponent words with its orientation sign. -/
structure Edge where
  a : Word
  b : Word
  c : Word
  sgn : ℤ
  deriving DecidableEq

/-- Fourteen representatives suffice after taking the field trace. Each
orbit of three determinants receives a factor of three. A cyclic shift
already gives the same determinant for the three singleton orbits. -/
def edges : List Edge :=
  [⟨(2, 2, 2), (1, 1, 1), (0, 0, 0), -1⟩,
   ⟨(2, 2, 2), (0, 1, 1), (1, 0, 0), 3⟩,
   ⟨(1, 2, 0), (0, 1, 2), (2, 0, 1), -1⟩,
   ⟨(1, 2, 0), (2, 1, 1), (0, 0, 2), -3⟩,
   ⟨(1, 2, 0), (0, 1, 1), (2, 0, 2), 3⟩,
   ⟨(1, 1, 2), (2, 2, 1), (0, 0, 0), -3⟩,
   ⟨(1, 1, 0), (2, 2, 1), (0, 0, 2), 3⟩,
   ⟨(1, 1, 0), (0, 2, 1), (2, 0, 2), -3⟩,
   ⟨(2, 1, 0), (0, 2, 1), (1, 0, 2), 1⟩,
   ⟨(0, 2, 2), (2, 1, 1), (1, 0, 0), -3⟩,
   ⟨(0, 2, 0), (1, 1, 1), (2, 0, 2), -3⟩,
   ⟨(0, 2, 0), (2, 1, 1), (1, 0, 2), 3⟩,
   ⟨(0, 1, 2), (2, 2, 1), (1, 0, 0), 3⟩,
   ⟨(0, 1, 0), (2, 2, 1), (1, 0, 2), -3⟩]

theorem edges_length : edges.length = 14 := by decide

private def turn (e : Edge) : Edge :=
  ⟨rot e.a, rot e.b, rot e.c, e.sgn⟩

/-- The suffix of each block gives the second digits of the three words
when they are sorted by first digit. Within a block the third digits run
through the six permutations. -/
private def block012 : List Edge :=
  [⟨(2, 2, 2), (1, 1, 1), (0, 0, 0), -1⟩,
   ⟨(1, 1, 2), (2, 2, 1), (0, 0, 0), -1⟩,
   turn (turn (⟨(2, 2, 2), (0, 1, 1), (1, 0, 0), 1⟩)),
   turn (turn (⟨(0, 2, 2), (2, 1, 1), (1, 0, 0), -1⟩)),
   ⟨(1, 1, 0), (2, 2, 1), (0, 0, 2), 1⟩,
   turn (⟨(0, 2, 0), (1, 1, 1), (2, 0, 2), -1⟩)]

private def block021 : List Edge :=
  [turn (turn (⟨(1, 1, 2), (2, 2, 1), (0, 0, 0), -1⟩)),
   turn (⟨(1, 1, 2), (2, 2, 1), (0, 0, 0), -1⟩),
   turn (turn (⟨(0, 1, 2), (2, 2, 1), (1, 0, 0), 1⟩)),
   turn (⟨(0, 1, 0), (2, 2, 1), (1, 0, 2), -1⟩),
   ⟨(1, 2, 0), (2, 1, 1), (0, 0, 2), -1⟩,
   turn (⟨(0, 2, 0), (2, 1, 1), (1, 0, 2), 1⟩)]

private def block102 : List Edge :=
  [turn (⟨(2, 2, 2), (0, 1, 1), (1, 0, 0), 1⟩),
   ⟨(0, 1, 0), (2, 2, 1), (1, 0, 2), -1⟩,
   ⟨(2, 2, 2), (0, 1, 1), (1, 0, 0), 1⟩,
   turn (⟨(1, 1, 0), (0, 2, 1), (2, 0, 2), -1⟩),
   ⟨(0, 1, 2), (2, 2, 1), (1, 0, 0), 1⟩,
   turn (⟨(1, 2, 0), (0, 1, 1), (2, 0, 2), 1⟩)]

private def block120 : List Edge :=
  [turn (⟨(0, 2, 2), (2, 1, 1), (1, 0, 0), -1⟩),
   turn (⟨(0, 1, 2), (2, 2, 1), (1, 0, 0), 1⟩),
   ⟨(1, 2, 0), (0, 1, 1), (2, 0, 2), 1⟩,
   turn (⟨(1, 1, 0), (2, 2, 1), (0, 0, 2), 1⟩),
   ⟨(1, 2, 0), (0, 1, 2), (2, 0, 1), -1⟩,
   turn (⟨(1, 2, 0), (2, 1, 1), (0, 0, 2), -1⟩)]

private def block201 : List Edge :=
  [turn (turn (⟨(1, 1, 0), (2, 2, 1), (0, 0, 2), 1⟩)),
   ⟨(0, 2, 0), (2, 1, 1), (1, 0, 2), 1⟩,
   turn (turn (⟨(0, 1, 0), (2, 2, 1), (1, 0, 2), -1⟩)),
   ⟨(2, 1, 0), (0, 2, 1), (1, 0, 2), 1⟩,
   ⟨(0, 2, 2), (2, 1, 1), (1, 0, 0), -1⟩,
   turn (turn (⟨(1, 1, 0), (0, 2, 1), (2, 0, 2), -1⟩))]

private def block210 : List Edge :=
  [⟨(0, 2, 0), (1, 1, 1), (2, 0, 2), -1⟩,
   turn (turn (⟨(1, 2, 0), (2, 1, 1), (0, 0, 2), -1⟩)),
   ⟨(1, 1, 0), (0, 2, 1), (2, 0, 2), -1⟩,
   turn (turn (⟨(0, 2, 0), (2, 1, 1), (1, 0, 2), 1⟩)),
   turn (turn (⟨(1, 2, 0), (0, 1, 1), (2, 0, 2), 1⟩)),
   turn (turn (⟨(0, 2, 0), (1, 1, 1), (2, 0, 2), -1⟩))]

private def rawEdges : List Edge :=
  block012 ++ block021 ++ block102 ++ block120 ++ block201 ++ block210

variable {R : Type*} [CommRing R]

/-- Determinant of the indicated rows in the given order. -/
def det3 (u v w : Fin 3 → R) : R :=
  (Matrix.of fun i j : Fin 3 => if i = 0 then u j else if i = 1 then v j else w j).det

def edgeTerm (f : Word → Fin 3 → R) (e : Edge) : R :=
  (e.sgn : R) * det3 (f e.a) (f e.b) (f e.c)

private def vand (X : Fin 3 → R) : R :=
  (X 1 - X 0) * (X 2 - X 0) * (X 2 - X 1)

private def splitMono (X Y Z : Fin 3 → R) (a : Word) (j : Fin 3) : R :=
  X j ^ a.1.val * Y j ^ a.2.1.val * Z j ^ a.2.2.val

/-- Summing over the third digits extracts their Vandermonde factor.
The remaining two digit permutations have a positive combined column
sign, leaving a permanent. -/
private def perm3 (u v w : Fin 3 → R) : R :=
  u 0 * v 1 * w 2 + u 1 * v 2 * w 0 + u 2 * v 0 * w 1 +
  u 2 * v 1 * w 0 + u 1 * v 0 * w 2 + u 0 * v 2 * w 1

private def mixed (X Y : Fin 3 → R) (a b c : ℕ) : R :=
  perm3 (fun j => Y j ^ a) (fun j => X j * Y j ^ b)
    (fun j => X j ^ 2 * Y j ^ c)

private theorem block012_eval (X Y Z : Fin 3 → R) :
    (block012.map (edgeTerm (splitMono X Y Z))).sum =
      mixed X Y 0 1 2 * vand Z := by
  simp [block012, turn, rot, edgeTerm, det3, Matrix.det_fin_three, Matrix.of_apply,
    splitMono, mixed, perm3, vand, show (2 : Fin 3).val = 2 from rfl]
  ring

private theorem block021_eval (X Y Z : Fin 3 → R) :
    (block021.map (edgeTerm (splitMono X Y Z))).sum =
      -mixed X Y 0 2 1 * vand Z := by
  simp [block021, turn, rot, edgeTerm, det3, Matrix.det_fin_three, Matrix.of_apply,
    splitMono, mixed, perm3, vand, show (2 : Fin 3).val = 2 from rfl]
  ring

private theorem block102_eval (X Y Z : Fin 3 → R) :
    (block102.map (edgeTerm (splitMono X Y Z))).sum =
      -mixed X Y 1 0 2 * vand Z := by
  simp [block102, turn, rot, edgeTerm, det3, Matrix.det_fin_three, Matrix.of_apply,
    splitMono, mixed, perm3, vand, show (2 : Fin 3).val = 2 from rfl]
  ring

private theorem block120_eval (X Y Z : Fin 3 → R) :
    (block120.map (edgeTerm (splitMono X Y Z))).sum =
      mixed X Y 1 2 0 * vand Z := by
  simp [block120, turn, rot, edgeTerm, det3, Matrix.det_fin_three, Matrix.of_apply,
    splitMono, mixed, perm3, vand, show (2 : Fin 3).val = 2 from rfl]
  ring

private theorem block201_eval (X Y Z : Fin 3 → R) :
    (block201.map (edgeTerm (splitMono X Y Z))).sum =
      mixed X Y 2 0 1 * vand Z := by
  simp [block201, turn, rot, edgeTerm, det3, Matrix.det_fin_three, Matrix.of_apply,
    splitMono, mixed, perm3, vand, show (2 : Fin 3).val = 2 from rfl]
  ring

private theorem block210_eval (X Y Z : Fin 3 → R) :
    (block210.map (edgeTerm (splitMono X Y Z))).sum =
      -mixed X Y 2 1 0 * vand Z := by
  simp [block210, turn, rot, edgeTerm, det3, Matrix.det_fin_three, Matrix.of_apply,
    splitMono, mixed, perm3, vand, show (2 : Fin 3).val = 2 from rfl]
  ring


/-- Summing the six signed permanents extracts the two remaining
Vandermonde factors. -/
private theorem mixed_sum (X Y : Fin 3 → R) :
    mixed X Y 0 1 2
        - mixed X Y 0 2 1
        - mixed X Y 1 0 2
        + mixed X Y 1 2 0
        + mixed X Y 2 0 1
        - mixed X Y 2 1 0 =
      vand X * vand Y := by
  simp [mixed, perm3, vand]
  ring

private theorem split_expansion (X Y Z : Fin 3 → R) :
    (rawEdges.map (edgeTerm (splitMono X Y Z))).sum = vand X * vand Y * vand Z := by
  simp only [rawEdges, List.map_append, List.sum_append,
    block012_eval, block021_eval, block102_eval,
    block120_eval, block201_eval, block210_eval]
  rw [← mixed_sum]
  ring

/-- The signed sum of the 36 row determinants equals the embedded norm,
with no multiplicity factor. -/
private theorem raw_expansion (p : ℕ) [Fact p.Prime] (x : Fin 3 → GaloisField p 3) :
    (rawEdges.map (edgeTerm (fun a j => mono p (x j) a))).sum =
      algebraMap (ZMod p) (GaloisField p 3)
        (Algebra.norm (ZMod p) ((x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1))) := by
  rw [norm_vandermonde_frobenius_factorization (galoisField3_parameters p).1]
  exact split_expansion x (fun j => x j ^ Nat.card (ZMod p))
    (fun j => x j ^ (Nat.card (ZMod p) ^ 2))


private def traced (p : ℕ) [Fact p.Prime] (x : Fin 3 → GaloisField p 3)
    (e : Edge) : ZMod p :=
  Algebra.trace (ZMod p) (GaloisField p 3) (edgeTerm (fun a j => mono p (x j) a) e)

private theorem expand_det3 (u v w : Fin 3 → R) :
    det3 u v w =
      u 0 * v 1 * w 2 + u 1 * v 2 * w 0 + u 2 * v 0 * w 1 -
      u 2 * v 1 * w 0 - u 1 * v 0 * w 2 - u 0 * v 2 * w 1 := by
  simp [det3, Matrix.det_fin_three, Matrix.of_apply] <;> ring

/-- Each row rotates by the same Frobenius automorphism. -/
private theorem traced_turn (p : ℕ) [Fact p.Prime] (x : Fin 3 → GaloisField p 3)
    (e : Edge) : traced p x (turn e) = traced p x e := by
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p 3)
  have hσ (y : GaloisField p 3) : σ y = y ^ Nat.card (ZMod p) := by
    rw [Nat.card_eq_fintype_card] <;> rfl
  have hrot (j : Fin 3) (a : Word) :
      mono p (x j) (rot a) = σ (mono p (x j) a) := by rw [mono_rot, hσ]
  let f : Word → Fin 3 → GaloisField p 3 := fun a j => mono p (x j) a
  have ht : edgeTerm f (turn e) = σ (edgeTerm f e) := by
    simp only [edgeTerm, expand_det3, turn, f, hrot,
      map_mul, map_add, map_sub, map_intCast]
  change Algebra.trace (ZMod p) (GaloisField p 3) (edgeTerm f (turn e)) =
    Algebra.trace (ZMod p) (GaloisField p 3) (edgeTerm f e)
  rw [ht]
  exact Algebra.trace_eq_of_algEquiv σ (edgeTerm f e)

private theorem traced_add (p : ℕ) [Fact p.Prime] (x : Fin 3 → GaloisField p 3)
    (a b c : Word) (s t : ℤ) :
    traced p x ⟨a, b, c, s + t⟩ =
      traced p x ⟨a, b, c, s⟩ + traced p x ⟨a, b, c, t⟩ := by
  simp only [traced, edgeTerm, Int.cast_add, add_mul, map_add]

private theorem traced_three (p : ℕ) [Fact p.Prime] (x : Fin 3 → GaloisField p 3)
    (a b c : Word) :
    traced p x ⟨a, b, c, 3⟩ =
      traced p x ⟨a, b, c, 1⟩ + traced p x ⟨a, b, c, 1⟩ +
      traced p x ⟨a, b, c, 1⟩ := by
  change traced p x ⟨a, b, c, (1 : ℤ) + 1 + 1⟩ = _
  rw [traced_add, traced_add]

private theorem traced_neg_three (p : ℕ) [Fact p.Prime] (x : Fin 3 → GaloisField p 3)
    (a b c : Word) :
    traced p x ⟨a, b, c, -3⟩ =
      traced p x ⟨a, b, c, -1⟩ + traced p x ⟨a, b, c, -1⟩ +
      traced p x ⟨a, b, c, -1⟩ := by
  change traced p x ⟨a, b, c, (-1 : ℤ) + (-1) + (-1)⟩ = _
  rw [traced_add, traced_add]

/-- Collect the explicit 36 summands into 11 orbits of size three and
three singleton orbits. -/
private theorem traced_collect (p : ℕ) [Fact p.Prime] (x : Fin 3 → GaloisField p 3) :
    (edges.map (traced p x)).sum = (rawEdges.map (traced p x)).sum := by
  simp only [edges, rawEdges, List.map_append, List.sum_append,
    block012, block021, block102, block120, block201, block210,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    traced_three, traced_neg_three, traced_turn]
  ac_rfl

/-- After contraction with the trace, just fourteen signed determinant
terms recover three times the norm of the Vandermonde. -/
theorem orbit_expansion (p : ℕ) [Fact p.Prime] (x : Fin 3 → GaloisField p 3) :
    (edges.map (fun e => Algebra.trace (ZMod p) (GaloisField p 3)
      (edgeTerm (fun a j => mono p (x j) a) e))).sum =
      (3 : ZMod p) * Algebra.norm (ZMod p) ((x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1)) := by
  have hmap (L : List Edge) :
      (L.map (traced p x)).sum = Algebra.trace (ZMod p) (GaloisField p 3)
        ((L.map (edgeTerm (fun a j => mono p (x j) a))).sum) := by
    induction L with
    | nil => simp
    | cons e L ih =>
      simp only [List.map_cons, List.sum_cons, ih, map_add] <;> rfl
  change (edges.map (traced p x)).sum = _
  rw [traced_collect, hmap, raw_expansion, trace_base_scalar, (galoisField3_parameters p).1] <;>
    simp [smul_eq_mul]

#print axioms orbit_expansion

end
end Heilbronn.Orbit

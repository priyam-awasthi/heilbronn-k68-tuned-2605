/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- Modified by Alex "pumpkinhe4d" Lipkinz with OpenAI Codex.
   Keep the generic Vandermonde identities for the orbit construction. -/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

namespace Heilbronn.FrobeniusDigits

open scoped BigOperators

def vandermondeSign : Nat → Nat → Nat → Int
  | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => 1
  | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1
  | _, _, _ => 0

def vandermondeEval {R : Type*} [CommRing R] (X Y Z : R) : R :=
  ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
    (vandermondeSign a.val b.val c.val : R) * X ^ a.val * Y ^ b.val * Z ^ c.val

/-- The sign table is exactly the coefficient table of the source's
Vandermonde polynomial. -/
theorem vandermondeEval_eq {R : Type*} [CommRing R] (X Y Z : R) :
    vandermondeEval X Y Z = (Y - X) * (Z - X) * (Z - Y) := by
  simp [vandermondeEval, vandermondeSign, Fin.sum_univ_succ]
  ring

/-- Expand a product of three-index finite sums into independent digit
vectors. This is the finite distributive step in Giraudin's digit convolution. -/
theorem prod_sum_three_functions {I A R : Type*} [Fintype I] [Fintype A]
    [DecidableEq I] [CommSemiring R] (f : I → A → A → A → R) :
    ∏ i, ∑ a, ∑ b, ∑ c, f i a b c =
      ∑ av : I → A, ∑ bv : I → A, ∑ cv : I → A,
        ∏ i, f i (av i) (bv i) (cv i) := by
  classical
  simp only [Fintype.prod_sum]

theorem prod_sum_three_dependent_functions {I : Type*} [Fintype I]
    [DecidableEq I] {R : Type*} [CommSemiring R]
    (A B C : I → Type*) [(i : I) → Fintype (A i)]
    [(i : I) → Fintype (B i)] [(i : I) → Fintype (C i)]
    (f : (i : I) → A i → B i → C i → R) :
    ∏ i, ∑ a : A i, ∑ b : B i, ∑ c : C i, f i a b c =
      ∑ av : (i : I) → A i, ∑ bv : (i : I) → B i,
        ∑ cv : (i : I) → C i, ∏ i, f i (av i) (bv i) (cv i) := by
  classical
  simp only [Fintype.prod_sum]

/-- The three digitwise Vandermonde coefficient arrays convolve into the
product of the Vandermonde polynomials at each Frobenius position. -/
theorem digitwise_vandermonde_factorization {R : Type*} [CommRing R]
    (X Y Z : Fin 3 → R) :
    ∑ av : Fin 3 → Fin 3, ∑ bv : Fin 3 → Fin 3, ∑ cv : Fin 3 → Fin 3,
      ∏ t : Fin 3,
        ((vandermondeSign (av t).val (bv t).val (cv t).val : R) *
          (X t) ^ (av t).val * (Y t) ^ (bv t).val * (Z t) ^ (cv t).val) =
      ∏ t : Fin 3, vandermondeEval (X t) (Y t) (Z t) := by
  calc
    _ = ∏ t : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (vandermondeSign a.val b.val c.val : R) *
          (X t) ^ a.val * (Y t) ^ b.val * (Z t) ^ c.val :=
      (prod_sum_three_functions (I := Fin 3) (A := Fin 3) (R := R)
        (fun t a b c => (vandermondeSign a.val b.val c.val : R) *
          (X t) ^ a.val * (Y t) ^ b.val * (Z t) ^ c.val)).symm
    _ = ∏ t : Fin 3, vandermondeEval (X t) (Y t) (Z t) := by
      apply Finset.prod_congr rfl
      intro t ht
      rfl

end Heilbronn.FrobeniusDigits
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0. -/

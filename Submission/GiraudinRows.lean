/- Copyright (c) 2026 Alex "pumpkinhe4d" Lipkinz with OpenAI Codex.
   Licensed under Apache-2.0. See LICENSE and NOTICE.
   Uses the coefficient lemma and source matrix interface of Max Petersen. -/
import Submission.OrbitContraction
import Mathlib.Algebra.Polynomial.Degree.Operations

/-! The three lists have nine, six and six weighted blocks, respectively.
The first two constant terms give the pivot and a control coordinate.
Fifteen triples of blocks reach the target. One has repeated words and vanishes.
The twist makes the first two coefficients of row A vanish before shifting.
Removing these two positions reduces the target degree from 69 to 67. -/
namespace Heilbronn.Orbit

noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

abbrev A := Fin 9
abbrev B := Fin 6
abbrev C := Fin 6
abbrev Index := C × B × A
abbrev E := Fin edges.length

def wordA : A → Word :=
  ![(2,2,2), (1,2,0), (1,1,2), (1,1,0), (2,1,0), (0,2,2), (0,2,0), (0,1,2), (0,1,0)]
def wordB : B → Word :=
  ![(2,2,1), (0,1,2), (1,1,1), (2,1,1), (0,2,1), (0,1,1)]
def wordC : C → Word :=
  ![(1,0,2), (2,0,2), (1,0,0), (0,0,2), (0,0,0), (2,0,1)]
def offA : A → ℕ := ![0, 1, 3, 5, 6, 7, 9, 11, 13]
def offB : B → ℕ := ![0, 1, 3, 4, 7, 11]
def offC : C → ℕ := ![0, 1, 2, 8, 10, 11]
def wtA : A → ℤ := ![1, 3, 9, 9, -3, -1, 3, -3, 9]
def wtB : B → ℤ := ![1, 1, 3, -3, 1, -3]
def wtC : C → ℤ := ![-1, -1, -3, 1, -1, -1]

def indexEdge (t : Index) : Edge :=
  ⟨wordA t.2.2, wordB t.2.1, wordC t.1, wtA t.2.2 * wtB t.2.1 * wtC t.1⟩

def addr (t : Index) := offA t.2.2 + offB t.2.1 + offC t.1

abbrev active (t : Index) : Prop := addr t = 13 ∧ wordA t.2.2 ≠ wordB t.2.1

/-- All weights are integral. The extra factor three is harmless when p ≥ 5. -/
def tripled (e : Edge) : Edge :=
  ⟨e.a, e.b, e.c, e.sgn + e.sgn + e.sgn⟩

def pick : Fin 14 → Index :=
  ![(4,2,0), (2,5,0), (5,1,1), (3,3,1), (1,5,1), (4,0,2), (3,0,3),
    (1,4,3), (0,4,4), (2,3,5), (1,2,6), (0,3,6), (2,0,7), (0,0,8)]

theorem pick_injective : ∀ i j : Fin 14, pick i = pick j → i = j := by decide

set_option maxHeartbeats 16000000 in
theorem reach : ∀ t : Index, active t ↔ ∃ i : Fin 14, pick i = t := by
  -- The implication searches the table only when the address matches.
  have hfwd : ∀ (c : C) (b : B) (a : A),
      active (c,b,a) → ∃ i : Fin 14, pick i = (c,b,a) := by decide
  have hbwd : ∀ i : Fin 14, active (pick i) := by decide
  intro t
  constructor
  · rcases t with ⟨c,b,a⟩
    exact hfwd c b a
  · rintro ⟨i,rfl⟩
    exact hbwd i

theorem decoded : ∀ i : Fin 14, indexEdge (pick i) = tripled (edges.get i) := by decide

private theorem sum_get {α R : Type} [AddCommMonoid R] (l : List α) (f : α → R) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons]
    change (∑ i : Fin (t.length + 1), f ((a :: t).get i)) = f a + (t.map f).sum
    rw [Fin.sum_univ_succ]
    exact congrArg (fun r => f a + r) ih

/-- Check the support once, independently of the field and the labels. -/
theorem sum_support {R : Type} [AddCommMonoid R] (f : Edge → R) :
    (∑ c : C, ∑ b : B, ∑ a : A,
       if active (c,b,a) then f (indexEdge (c,b,a)) else 0) = (edges.map (fun e => f (tripled e))).sum := by
  have he : (Finset.univ.filter (fun t : Index => active t)) =
      Finset.univ.image pick := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, reach]
  have hi : Function.Injective pick := fun i j h => pick_injective i j h
  calc
    _ = ∑ t ∈ Finset.univ.filter (fun t : Index => active t), f (indexEdge t) := by
      simp only [Finset.sum_filter, Fintype.sum_prod_type]
    _ = ∑ i : Fin 14, f (tripled (edges.get i)) := by
      rw [he, Finset.sum_image hi.injOn]
      exact Finset.sum_congr rfl fun i _ => congrArg f (decoded i)
    _ = _ := sum_get edges (fun e => f (tripled e))

abbrev IA := A × Fin 3
abbrev IB := B × Fin 3
abbrev IC := C × Fin 5
def posA (z : IA) := 5 * offA z.1 + z.2.val - 2
def posB (z : IB) := 5 * offB z.1 + z.2.val
def posC (z : IC) := 5 * offC z.1 + (4 - z.2.val)

theorem posA_le : ∀ z : IA, posA z ≤ 67 := by decide
theorem posB_le : ∀ z : IB, posB z ≤ 67 := by decide
theorem posC_le : ∀ z : IC, posC z ≤ 67 := by decide

theorem select (c : C) (s : Fin 5) (b : B) (j : Fin 3) (a : A) (i : Fin 3)
    (hpos : 2 ≤ 5 * offA a + i.val) :
    posA (a,i) + posB (b,j) + posC (c,s) = 67 ↔
      addr (c,b,a) = 13 ∧ i.val + j.val = s.val := by
  simp only [posA, posB, posC, addr]
  constructor
  · intro h
    have ha : offA a + offB b + offC c = 13 := by omega
    exact ⟨ha, by omega⟩
  · rintro ⟨ha, hs⟩
    omega

variable (p : ℕ) [Fact p.Prime]

def termA (x : GaloisField p 3) (z : IA) :=
  (wtA z.1 : ZMod p) * shiftedBase p x (wordA z.1) z.2

def termB (x : GaloisField p 3) (z : IB) :=
  (wtB z.1 : ZMod p) * base p x (wordB z.1) z.2

def termC (x : GaloisField p 3) (z : IC) :=
  (wtC z.1 : ZMod p) * Algebra.trace (ZMod p) (GaloisField p 3)
    ((Encoding.galoisField3PowerBasis p).gen ^ z.2.val * (mono p x (wordC z.1) * (twist p)⁻¹))

def poly {ι : Type} [Fintype ι] (pos : ι → ℕ) (f : ι → ZMod p) :=
  ∑ z : ι, Polynomial.monomial (pos z) (f z)

theorem deg {ι : Type} [Fintype ι] (pos : ι → ℕ) (f : ι → ZMod p)
    (h : ∀ z, pos z ≤ 67) : (poly p pos f).natDegree < 68 := by
  apply lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le (s := Finset.univ)
    (n := 67) (fun z => Polynomial.monomial (pos z) (f z)) ?_) (by decide : (67 : ℕ) < 68)
  intro z _
  exact (Polynomial.natDegree_monomial_le (f z)).trans (h z)

open Heilbronn.Encoding

/-- Recover any coefficient of the row polynomial. -/
theorem coeff_at {ι : Type} [Fintype ι] (pos : ι → ℕ) (f : ι → ZMod p) (v : ℕ) :
    (poly p pos f).coeff v = ∑ z : ι, if pos z = v then f z else 0 := by
  rw [poly, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro z _
  simp [Polynomial.coeff_monomial, eq_comm]

private theorem posB_first : ∀ (i : Fin 3) (z : IB), posB z = i.val → z = (0,i) := by
  decide

private theorem early_pos : ∀ z : IA, posA z < 3 → z.1 = 0 := by decide

private theorem below_shift : ∀ (a : A) (i : Fin 3),
    ¬ 2 ≤ 5 * offA a + i.val → a = 0 ∧ i ≠ 2 := by decide

private theorem first_term (x : GaloisField p 3) (i : Fin 3) :
    termA p x (0,i) = if i = 2 then Algebra.norm (ZMod p) x ^ 2 else 0 := by
  change ((1 : ℤ) : ZMod p) * shiftedBase p x (2,2,2) i = _
  rw [Int.cast_one, one_mul, shiftedBase_norm]

/-- The two indices truncated to zero by natural subtraction have zero
coefficient. The remaining entry of block zero now supplies the pivot. -/
theorem first_block (x : GaloisField p 3) (v : ℕ) (hv : v < 3) :
    (poly p posA (termA p x)).coeff v =
      if v = 0 then Algebra.norm (ZMod p) x ^ 2 else 0 := by
  rw [coeff_at, Fintype.sum_eq_single ((0,2) : IA)]
  · have ht : termA p x ((0,2) : IA) = Algebra.norm (ZMod p) x ^ 2 := by
      rw [first_term, if_pos (rfl : (2 : Fin 3) = 2)]
    rw [show posA ((0,2) : IA) = 0 by decide, ht]
    by_cases hv0 : v = 0
    · subst v
      rfl
    · rw [if_neg hv0, if_neg (Ne.symm hv0)]
  · rintro ⟨a,i⟩ hz
    by_cases h : posA (a,i) = v
    · have ha : a = 0 := early_pos (a,i) (h.trans_lt hv)
      subst a
      have hi : i ≠ 2 := fun hi => hz (by rw [hi])
      rw [if_pos h, first_term, if_neg hi]
    · exact if_neg h

theorem pivot (x : GaloisField p 3) :
    (poly p posA (termA p x)).coeff 0 = Algebra.norm (ZMod p) x ^ 2 := by
  simpa using first_block p x 0 (by decide)

/-- The word 221 is the squared norm times the inverse second conjugate.
Here we keep all three coordinates, including the two higher ones. -/
theorem second_block (x : GaloisField p 3) (i : Fin 3) :
    (poly p posB (termB p x)).coeff i.val =
      Algebra.norm (ZMod p) x ^ 2 * (galoisField3Basis p).repr (galoisField3Relabel p x) i := by
  rw [coeff_at, Fintype.sum_eq_single ((0,i) : IB)]
  · have hpos : posB ((0,i) : IB) = i.val := by
      change 5 * 0 + i.val = i.val
      omega
    rw [if_pos hpos]
    change ((1 : ℤ) : ZMod p) * base p x (2,2,1) i = _
    rw [Int.cast_one, one_mul, base, mono_pow]
    change (galoisField3Basis p).repr
      (x ^ (2 + 2 * Nat.card (ZMod p) + 1 * Nat.card (ZMod p) ^ 2)) i = _
    rw [one_mul]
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
    rw [hpower, map_smul, Finsupp.smul_apply, smul_eq_mul]
  · intro z hz
    exact if_neg (fun h => hz (posB_first i z h))


def contribution (x : Fin 3 → GaloisField p 3) (c : IC) (b : IB) (a : IA) : ZMod p :=
  if posA a + posB b + posC c = 67 then
    det3 (fun t => termA p (x t) a) (fun t => termB p (x t) b)
      (fun t => termC p (x t) c)
  else 0

/-- Move the three integer weights to the last row, using
multilinearity. The resulting coefficient is three times the signed orbit size. -/
private theorem move_weights (x : Fin 3 → GaloisField p 3) (c : C) (s : Fin 5)
    (b : B) (j : Fin 3) (a : A) (i : Fin 3) :
    det3 (fun t => termA p (x t) (a,i)) (fun t => termB p (x t) (b,j))
      (fun t => termC p (x t) (c,s)) =
    det3 (fun t => shiftedBase p (x t) (indexEdge (c,b,a)).a i)
      (fun t => base p (x t) (indexEdge (c,b,a)).b j)
      (fun t => third p (x t) (indexEdge (c,b,a)) s) := by
  simp [det3, termA, termB, termC, indexEdge, third, Matrix.det_fin_three, Matrix.of_apply,
    Int.cast_mul] <;> ring

/-- After the shift the two discarded entries in the first block
are zero. Thus their truncated positions never change the contraction. -/
private theorem contribution_eq (x : Fin 3 → GaloisField p 3)
    (c : C) (s : Fin 5) (b : B) (j : Fin 3) (a : A) (i : Fin 3) :
    contribution p x (c,s) (b,j) (a,i) =
      if addr (c,b,a) = 13 ∧ i.val + j.val = s.val then
        det3 (fun t => termA p (x t) (a,i)) (fun t => termB p (x t) (b,j))
          (fun t => termC p (x t) (c,s))
      else 0 := by
  by_cases hpos : 2 ≤ 5 * offA a + i.val
  · simp only [contribution, select c s b j a i hpos]
  · obtain ⟨ha, hi⟩ := below_shift a i hpos
    subst a
    have hz (t : Fin 3) : termA p (x t) (0,i) = 0 := by
      rw [first_term, if_neg hi]
    have hdet (u v : Fin 3 → ZMod p) : det3 (fun _ => 0) u v = 0 := by
      simp [det3, Matrix.det_fin_three, Matrix.of_apply]
    simp [contribution, hz, hdet]

def traceTerm (x : Fin 3 → GaloisField p 3) (e : Edge) : ZMod p :=
  Algebra.trace (ZMod p) (GaloisField p 3) (edgeTerm (fun a t => mono p (x t) a) e)

private theorem trace_sum_triple (x : Fin 3 → GaloisField p 3) (l : List Edge) :
    (l.map (fun e => traceTerm p x (tripled e))).sum =
      3 * (l.map (traceTerm p x)).sum := by
  have ht (e : Edge) : traceTerm p x (tripled e) = 3 * traceTerm p x e := by
    simp only [traceTerm, tripled, edgeTerm, Int.cast_add, add_mul, map_add]
    ring
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, ht e, mul_add]

private theorem repeated (x : Fin 3 → GaloisField p 3) (e : Edge) (he : e.a = e.b) :
    traceTerm p x e = 0 := by
  have hzero (u v : Fin 3 → GaloisField p 3) : det3 u u v = 0 := by
    simp [det3, Matrix.det_fin_three, Matrix.of_apply] <;> ring
  simp only [traceTerm, edgeTerm, he, hzero, mul_zero, map_zero]

theorem block_sum (x : Fin 3 → GaloisField p 3) (c : C) (b : B) (a : A) :
    (∑ s : Fin 5, ∑ j : Fin 3, ∑ i : Fin 3,
      contribution p x (c,s) (b,j) (a,i)) =
    if active (c,b,a) then traceTerm p x (indexEdge (c,b,a)) else 0 := by
  by_cases h : addr (c,b,a) = 13
  · have hh : (∑ s : Fin 5, ∑ j : Fin 3, ∑ i : Fin 3,
        contribution p x (c,s) (b,j) (a,i)) = traceTerm p x (indexEdge (c,b,a)) := by
      simp only [contribution_eq, and_iff_right h, move_weights]
      exact edge_contraction p x (indexEdge (c,b,a))
    rw [hh]
    by_cases hw : wordA a = wordB b
    · have hna : ¬ active (c,b,a) := fun ha => ha.2 hw
      rw [if_neg hna]
      exact repeated p x (indexEdge (c,b,a)) hw
    · rw [if_pos (show active (c,b,a) from ⟨h,hw⟩)]
  · simp [contribution_eq, active, h]

private theorem regroup {R : Type} [AddCommMonoid R]
    (F : Fin 5 → B → Fin 3 → A → R) :
    (∑ s, ∑ b, ∑ j, ∑ a, F s b j a) =
      ∑ b, ∑ a, ∑ s, ∑ j, F s b j a := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = ∑ s, ∑ a, ∑ j, F s b j a :=
      Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem all_blocks (x : Fin 3 → GaloisField p 3) :
    (∑ c : IC, ∑ b : IB, ∑ a : IA, contribution p x c b a) =
      (9 : ZMod p) * Algebra.norm (ZMod p)
        ((x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1)) := by
  calc
    _ = ∑ c : C, ∑ b : B, ∑ a : A, ∑ s : Fin 5, ∑ j : Fin 3, ∑ i : Fin 3,
          contribution p x (c,s) (b,j) (a,i) := by
        simp only [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro c _
        exact regroup (fun s b j a => ∑ i : Fin 3, contribution p x (c,s) (b,j) (a,i))
    _ = (edges.map (fun e => traceTerm p x (tripled e))).sum := by
        simp_rw [block_sum]
        exact sum_support (traceTerm p x)
    _ = 3 * (edges.map (traceTerm p x)).sum := trace_sum_triple p x edges
    _ = _ := by
      have he : (edges.map (traceTerm p x)).sum =
          (3 : ZMod p) * Algebra.norm (ZMod p)
            ((x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1)) := orbit_expansion p x
      rw [he]
      ring

end
end Heilbronn.Orbit

namespace Heilbronn.Giraudin

open Heilbronn.Orbit Heilbronn.Encoding
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def rawPositionPolynomialMatrix (p : ℕ) [Fact p.Prime] (x : Fin 3 → GaloisField p 3) :
    Matrix (Fin 3) (Fin 3) (Polynomial (ZMod p)) :=
  Matrix.of (fun i j => if i = 0 then poly p posA (termA p (x j)) else
    if i = 1 then poly p posB (termB p (x j)) else poly p posC (termC p (x j)))

theorem rawPositionPolynomialMatrix_natDegree_lt (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) : ∀ i j, (rawPositionPolynomialMatrix p x i j).natDegree < 68 := by
  intro i j
  fin_cases i
  · exact deg p posA (termA p (x j)) posA_le
  · exact deg p posB (termB p (x j)) posB_le
  · exact deg p posC (termC p (x j)) posC_le

theorem raw_position_det_coeff_eq_nine_norm (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) :
    (rawPositionPolynomialMatrix p x).det.coeff 67 =
      (9 : ZMod p) * Algebra.norm (ZMod p)
        ((x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1)) := by
  refine Eq.trans ?_ (all_blocks p x)
  exact Heilbronn.CompositeWindow.coeff_det_three_row_monomial_sums
    (R := ZMod p) (s₀ := Finset.univ) (s₁ := Finset.univ) (s₂ := Finset.univ)
    (p₀ := posA) (p₁ := posB) (p₂ := posC)
    (d₀ := fun a j => termA p (x j) a)
    (d₁ := fun b j => termB p (x j) b)
    (d₂ := fun c j => termC p (x j) c) 67

open scoped Classical in
/-- The nonzero labels use an invertible, base-field column scaling.
Retaining the zero column without scaling keeps the distinct-label lemma
valid even for triples containing the zero label. -/
def sourceScale (p : ℕ) [Fact p.Prime] (x : GaloisField p 3) : ZMod p :=
  if x = 0 then 1 else (Algebra.norm (ZMod p) x ^ 2)⁻¹

theorem sourceScale_ne_zero (p : ℕ) [Fact p.Prime] (x : GaloisField p 3) :
    sourceScale p x ≠ 0 := by
  by_cases hx : x = 0
  · rw [sourceScale, if_pos hx]
    exact one_ne_zero
  · rw [sourceScale, if_neg hx]
    exact inv_ne_zero (galoisField3_nonzero_norm_sq p hx)

theorem sourceScale_cancel (p : ℕ) [Fact p.Prime] (x : GaloisField p 3) (hx : x ≠ 0) :
    sourceScale p x * Algebra.norm (ZMod p) x ^ 2 = 1 := by
  rw [sourceScale, if_neg hx]
  exact inv_mul_cancel₀ (galoisField3_nonzero_norm_sq p hx)

def sourcePositionPolynomialMatrix (p : ℕ) [Fact p.Prime] (x : Fin 3 → GaloisField p 3) :
    Matrix (Fin 3) (Fin 3) (Polynomial (ZMod p)) :=
  Matrix.of (fun i j => Polynomial.C (sourceScale p (x j)) *
    (if i = 0 then poly p posA (termA p (x j)) else
      if i = 1 then poly p posB (termB p (x j)) else poly p posC (termC p (x j))))

theorem source_entry (p : ℕ) [Fact p.Prime] (x : Fin 3 → GaloisField p 3) (i j : Fin 3) :
    sourcePositionPolynomialMatrix p x i j =
      Polynomial.C (sourceScale p (x j)) * rawPositionPolynomialMatrix p x i j := rfl

theorem sourcePositionPolynomialMatrix_natDegree_lt (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) : ∀ i j, (sourcePositionPolynomialMatrix p x i j).natDegree < 68 := by
  intro i j
  rw [source_entry, Polynomial.natDegree_C_mul_of_isUnit
    (isUnit_iff_ne_zero.mpr (sourceScale_ne_zero p (x j)))]
  exact rawPositionPolynomialMatrix_natDegree_lt p x i j

/-- At a nonzero label the first three coefficients of the first row
are 1, 0, 0. -/
theorem source_first_coeff {r : ℕ} [Fact r.Prime] (x : Fin 3 → GaloisField r 3)
    (i : Fin 3) (hi : x i ≠ 0) (v : ℕ) (hv : v < 3) :
    (sourcePositionPolynomialMatrix r x 0 i).coeff v = if v = 0 then 1 else 0 := by
  rw [source_entry, Polynomial.coeff_C_mul]
  change sourceScale r (x i) * (poly r posA (termA r (x i))).coeff v = _
  rw [first_block r (x i) v hv]
  by_cases h : v = 0
  · simp only [if_pos h, sourceScale_cancel r (x i) hi]
  · simp only [if_neg h, mul_zero]

theorem source_first_one {r : ℕ} [Fact r.Prime] (x : Fin 3 → GaloisField r 3)
    (i : Fin 3) (hi : x i ≠ 0) :
    (sourcePositionPolynomialMatrix r x 0 i).coeff 0 = 1 := by
  simpa using source_first_coeff x i hi 0 (by decide)

theorem source_pivot {p : ℕ} [Fact p.Prime] (x : Fin 3 → GaloisField p 3)
    (j : Fin 3) (hj : x j ≠ 0) :
    (sourcePositionPolynomialMatrix p x 0 j).coeff 0 = 1 :=
  source_first_one x j hj

theorem source_first_fixed {r : ℕ} [Fact r.Prime] (x : Fin 3 → GaloisField r 3)
    (i j : Fin 3) (hi : x i ≠ 0) (hj : x j ≠ 0) (v : ℕ) (hv : v < 3) :
    (sourcePositionPolynomialMatrix r x 0 i).coeff v =
      (sourcePositionPolynomialMatrix r x 0 j).coeff v := by
  rw [source_first_coeff x i hi v hv, source_first_coeff x j hj v hv]

/-- At a nonzero label, the first three coefficients in the second row
are the coordinates of the inverse second Frobenius conjugate. -/
theorem source_second_coord {r : ℕ} [Fact r.Prime] (x : Fin 3 → GaloisField r 3)
    (i : Fin 3) (hi : x i ≠ 0) (v : Fin 3) :
    (sourcePositionPolynomialMatrix r x 1 i).coeff v.val =
      (galoisField3Basis r).repr (galoisField3Relabel r (x i)) v := by
  rw [source_entry, Polynomial.coeff_C_mul]
  change sourceScale r (x i) * (poly r posB (termB r (x i))).coeff v.val = _
  rw [second_block r (x i) v, ← mul_assoc, sourceScale_cancel r (x i) hi, one_mul]

theorem source_control {p : ℕ} [Fact p.Prime] (x : Fin 3 → GaloisField p 3)
    (j : Fin 3) (hj : x j ≠ 0) :
    (sourcePositionPolynomialMatrix p x 1 j).coeff 0 = galoisField3Phi p (x j) :=
  source_second_coord x j hj 0

theorem source_second_separates {r : ℕ} [Fact r.Prime] (x : Fin 3 → GaloisField r 3)
    (i j : Fin 3) (hi : x i ≠ 0) (hj : x j ≠ 0) (hne : x i ≠ x j) :
    ∃ v : ℕ, v < 3 ∧ (sourcePositionPolynomialMatrix r x 1 i).coeff v ≠
      (sourcePositionPolynomialMatrix r x 1 j).coeff v := by
  by_contra h
  apply hne
  apply galoisField3Relabel_injective r
  apply (galoisField3Basis r).repr.injective
  ext v
  by_contra hv
  apply h
  refine ⟨v.val, v.isLt, ?_⟩
  rw [source_second_coord x i hi v, source_second_coord x j hj v]
  exact hv

/-- Column scaling multiplies every determinant coefficient by a
nonzero constant. -/
theorem source_det_scaled (p : ℕ) [Fact p.Prime] (x : Fin 3 → GaloisField p 3) :
    (sourcePositionPolynomialMatrix p x).det =
      Polynomial.C (sourceScale p (x 0) * sourceScale p (x 1) * sourceScale p (x 2)) *
        (rawPositionPolynomialMatrix p x).det := by
  simp only [Matrix.det_fin_three, source_entry, map_mul]
  ring

theorem source_position_det_coeff_eq_scaled_nine_norm (p : ℕ) [Fact p.Prime]
    (x : Fin 3 → GaloisField p 3) :
    (sourcePositionPolynomialMatrix p x).det.coeff 67 =
      (sourceScale p (x 0) * sourceScale p (x 1) * sourceScale p (x 2)) *
        ((9 : ZMod p) * Algebra.norm (ZMod p)
          ((x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1))) := by
  rw [source_det_scaled, Polynomial.coeff_C_mul, raw_position_det_coeff_eq_nine_norm]


theorem source_position_det_coeff_ne_zero_of_five_le (p : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (x : Fin 3 → GaloisField p 3)
    (h01 : x 0 ≠ x 1) (h02 : x 0 ≠ x 2) (h12 : x 1 ≠ x 2) :
    (sourcePositionPolynomialMatrix p x).det.coeff 67 ≠ 0 := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have hdiv : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h
    have := Nat.le_of_dvd (by decide : 0 < 3) hdiv
    omega
  rw [source_position_det_coeff_eq_scaled_nine_norm]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (sourceScale_ne_zero p (x 0))
    (sourceScale_ne_zero p (x 1))) (sourceScale_ne_zero p (x 2))) ?_
  have h9 : (9 : ZMod p) ≠ 0 := by
    rw [show (9 : ZMod p) = (3 : ZMod p) * 3 by norm_num]
    exact mul_ne_zero h3 h3
  exact mul_ne_zero h9 (Heilbronn.Encoding.norm_vandermonde_nonzero
    (x 0) (x 1) (x 2) h01 h02 h12)

#print axioms source_position_det_coeff_ne_zero_of_five_le
#print axioms source_pivot
#print axioms source_control
#print axioms source_first_fixed
#print axioms source_second_separates

end
end Heilbronn.Giraudin

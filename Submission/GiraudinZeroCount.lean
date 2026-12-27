/- Copyright OpenAI. Licensed under the Apache License, Version 2.0. -/
/- Modified by Alex "pumpkinhe4d" Lipkinz with OpenAI Codex.
   Restrict each shell to normals satisfying the source kernel condition.
   Charge their cardinality against the first Smith divisor. -/
import Submission.GiraudinShellGeometry
import Submission.NormalScore
import Submission.GiraudinSlabLaw

/-! Adaptation of the local reference's `ZeroDeterminantCount`, `ZeroCombinedShell`,
and `ZeroGlobalCount`: composite row data, mixed pairing moment, and slab weights. -/

namespace OAI

set_option maxHeartbeats 1500000

noncomputable section

namespace Problem355.ZeroDeterminantCount

open Matrix PrimitiveNormal
open scoped Matrix BigOperators
attribute [local instance] Classical.propDecidable

abbrev IntMatrix := Matrix (Fin 3) (Fin 3) ℤ
abbrev IntVector := Fin 3 → ℤ

/-- Data for the composite row lattice. The moment field concerns the whole
lattice at once, with its mixed congruences. -/
structure RowData where
  h : ℕ
  E : ℕ
  I : ℕ
  L : Submodule ℤ IntVector
  h_one : 1 ≤ h
  E_pos : 0 < E
  I_pos : 0 < I
  E_le_h : E ≤ h
  contains : ∀ v : IntVector, E • v ∈ L
  index_eq : L.toAddSubgroup.index = I
  cube : (E : ℝ) ^ 3 ≤ (I : ℝ) * (h : ℝ) ^ 2
  moment : ∀ (T : Finset IntVector) (R : ℕ), E ≤ 2 * R →
    (∀ x ∈ T, ‖toEuclidean x‖ < 2 * (R : ℝ)) →
    (∀ x ∈ T, IsPrimitive x) →
    ∑ x ∈ T, (PairingDivisor.pairingDivisor L.toAddSubgroup x : ℝ) ^ 3 ≤
      2048 * (R : ℝ)^3 * (I : ℝ)

def planeConstant : ℝ := (144 * Real.pi) ^ 3
lemma planeConstant_nonneg : 0 ≤ planeConstant := by unfold planeConstant; positivity

theorem affine_shell_le (D : RowData) (q R : ℕ)
    (T : Finset IntVector) (hR : 0 < R)
    (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (hnorm : ∀ x ∈ T, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (F : IntVector → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ D.L)
    (W : IntMatrix → ℝ) (N Ca : ℝ) (hN : 0 ≤ N) (hCa : 0 ≤ Ca)
    (hcoord : ∀ x ∈ T, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hweight : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col → W A ≤ Ca)
    (hexclude : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col →
      0 < W A → (D.h : ℝ) < 4 * ‖toEuclidean x‖) :
    (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A =>
      AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col), W A) ≤
      131072 * planeConstant * Ca * N ^ 6 / (D.I : ℝ) ^ 2 := by
  classical
  let F' := fun x => (F x).filter (fun A =>
    AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col)
  by_cases hER : D.E ≤ 2 * (4 * R)
  · let T' := fun x => RowLatticeMatrices.rowFamily x D.L (F' x)
      (fun A ha => hF x A (Finset.mem_filter.mp ha).1)
    let V := fun x u => W ((RowLatticeMatrices.rowsEquiv x D.L).symm u).val
    have htransport (x : IntVector) : ∑ u ∈ T' x, V x u = ∑ A ∈ F' x, W A :=
      RowLatticeMatrices.sum_rowFamily x D.L (F' x) _ W
    have hI : (0 : ℝ) < D.I := by exact_mod_cast D.I_pos
    have hR' : (0 : ℝ) < R := by exact_mod_cast hR
    have hC : 0 ≤ Ca * planeConstant * N ^ 6 := by unfold planeConstant; positivity
    -- Enlarge the moment radius, retaining R for the lower bound on
    -- the normal length. The third moment pays 4^3, so 2048 * 64 = 131072.
    have hmoment :
        (∑ x ∈ T, (PairingDivisor.pairingDivisor D.L.toAddSubgroup x : ℝ) ^ 3) ≤
          131072 * (R : ℝ) ^ 3 * (D.I : ℝ) := by
      calc
        _ ≤ 2048 * ((4 * R : ℕ) : ℝ) ^ 3 * (D.I : ℝ) := by
          refine D.moment T (4 * R) hER ?_ hprimitive
          intro x hx
          push_cast
          linarith only [(hnorm x hx).2, hR']
        _ = _ := by push_cast; ring
    have hb := ZeroShell.affine_shell_sum_le T (fun x => ∑ u ∈ T' x, V x u)
      (fun x => (PairingDivisor.pairingDivisor D.L.toAddSubgroup x : ℝ))
      (fun x => ‖toEuclidean x‖)
      (fun x => ZLattice.covolume (IntegralPlaneLattice.latticeIn x D.L))
      (R : ℝ) (D.I : ℝ) (Ca * planeConstant * N ^ 6) 131072 hR' hI hC
      (fun x hx => by
        obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one x).mp (hprimitive x hx)
        exact_mod_cast (PairingDivisor.pairingDivisor_pos_and_dvd D.L.toAddSubgroup x z hz
          D.E D.E_pos D.contains).1)
      (fun x hx => (hnorm x hx).1)
      (fun x hx => by
        rw [ZeroAffineShell.canonical_pairing_covolume x (hprimitive x hx) D.L D.E
          D.E_pos D.contains, D.index_eq])
      (fun x hx => by
        obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one x).mp (hprimitive x hx)
        exact ZeroAffineShell.weighted_lattice_fibre_le x z hz D.L D.E D.E_pos D.contains
          (T' x) (V x) N Ca hN hCa
          (fun u hu => by
            have ha := Finset.mem_filter.mp ((RowLatticeMatrices.mem_rowFamily x D.L (F' x) _ u).mp hu)
            exact hweight x hx _ ha.1 ha.2)
          (RowLatticeMatrices.rowFamily_norm_le_four_mul x D.L (F' x) _ hN
            (fun A ha => hcoord x hx A (Finset.mem_filter.mp ha).1))
          (RowLatticeMatrices.rowFamily_independent_of_projections x D.L (F' x) _
            (fun A ha => hproj x hx A (Finset.mem_filter.mp ha).1)))
      hmoment
    simp_rw [htransport] at hb
    convert hb using 1
    ring
  · have hRh : (2 : ℝ) * (4 * (R : ℝ)) ≤ D.h := by
      exact_mod_cast (show 2 * (4 * R) ≤ D.h from
        (le_of_lt (Nat.lt_of_not_ge hER)).trans D.E_le_h)
    have hz : (∑ x ∈ T, ∑ A ∈ F' x, W A) ≤ 0 := by
      apply Finset.sum_nonpos
      intro x hx
      apply Finset.sum_nonpos
      intro A ha
      have hm := Finset.mem_filter.mp ha
      exact le_of_not_gt (fun hw => by
        have hc := hexclude x hx A hm.1 hm.2 hw
        have hn := (hnorm x hx).2
        linarith only [hc, hn, hRh])
    exact hz.trans (by unfold planeConstant; positivity)

/-- The factor in the two shell bounds is governed by E³ / I.
Choosing its square root as the geometric scale isolates the charge Z.
No lower bound on q in terms of h² is used here. -/
private theorem effective_scale (D : RowData) (q : ℕ) (hq : 0 < q)
    (Z U : ℝ) (hparam : (D.E : ℝ)^3 * Z ≤ (D.I : ℝ) * (q : ℝ) * U) :
    ∃ t : ℝ, (D.E : ℝ)^3 ≤ (D.I : ℝ) * t^2 ∧ t^2 * Z / (q : ℝ) ≤ U := by
  have hI : (0 : ℝ) < D.I := by exact_mod_cast D.I_pos
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  let t := Real.sqrt ((D.E : ℝ)^3 / (D.I : ℝ))
  have ht : t^2 = (D.E : ℝ)^3 / (D.I : ℝ) :=
    Real.sq_sqrt (by positivity)
  refine ⟨t, ?_, ?_⟩
  · rw [ht]
    apply le_of_eq
    field_simp <;> ring
  · calc
      _ = ((D.E : ℝ)^3 * Z) / ((D.I : ℝ) * (q : ℝ)) := by rw [ht]; field_simp <;> ring
      _ ≤ U := (div_le_iff₀ (by positivity : 0 < (D.I : ℝ) * (q : ℝ))).mpr
        (by rw [mul_comm U]; exact hparam)

theorem additional_shell_le (D : RowData) (q : ℕ) [Fact q.Prime]
    (hEq : IsUnit (D.E : ZMod q)) (Z U : ℝ)
    (hparam : (D.E : ℝ)^3 * Z ≤ (D.I : ℝ) * (q : ℝ) * U)
    (i j : Fin 3) (hij : i ≠ j) (T : Finset IntVector)
    (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (hspan : ∀ x ∈ T, ¬ ∃ a : ZMod q, (fun s => (x s : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j)
    (F : IntVector → Finset IntMatrix)
    (hF : ∀ x ∈ T, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ D.L)
    (W : IntMatrix → ℝ) (R N Cg : ℝ) (hR : 1 ≤ R)
    (hN : 0 ≤ N) (hCg : 0 ≤ Cg)
    (hnorm : ∀ x ∈ T, R ≤ ‖toEuclidean x‖ ∧ ‖toEuclidean x‖ ≤ 2 * R)
    (hequal : ∀ x ∈ T, ∀ A ∈ F x, ∀ s, (A s i : ZMod q) = (A s j : ZMod q))
    (hcoord : ∀ x ∈ T, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hweight : ∀ x ∈ T, ∀ A ∈ F x, W A ≤ Cg * (q : ℝ) ^ 2)
    (hcard : (T.card : ℝ) ≤ 125 * R^3 * Z) :
    (∑ x ∈ T, ∑ A ∈ F x, W A) ≤
      125 * planeConstant * (Cg * U) * N ^ 6 / (D.I : ℝ) ^ 2 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have hI : (0 : ℝ) < D.I := by exact_mod_cast D.I_pos
  obtain ⟨t, hcube, hratio⟩ := effective_scale D q (Fact.out : q.Prime).pos Z U hparam
  have hb := RowLatticeEqualShell.weighted_matrix_shell_bound q D.L D.E D.E_pos
    hEq D.contains i j hij T hprimitive hspan F hF W R N D.I t
    (Cg * (q : ℝ) ^ 2) hR hN hI (by positivity)
    (by rw [D.index_eq]) hcube hnorm hequal hcoord hproj hweight Z hcard
  calc
    _ ≤ 125 * (144 * Real.pi) ^ 3 * (Cg * (q : ℝ) ^ 2) *
        N ^ 6 * t ^ 2 / ((q : ℝ) ^ 3 * (D.I : ℝ) ^ 2) * Z := hb
    _ = (125 * planeConstant * Cg * N ^ 6 / (D.I : ℝ) ^ 2) *
        (t ^ 2 * Z / (q : ℝ)) := by
      unfold planeConstant
      field_simp <;> ring
    _ ≤ (125 * planeConstant * Cg * N ^ 6 / (D.I : ℝ) ^ 2) * U :=
      mul_le_mul_of_nonneg_left hratio (by unfold planeConstant; positivity)
    _ = _ := by ring

theorem special_shell_le (D : RowData) (q R : ℕ) (hq : 0 < q) (hR : 0 < R)
    (T : Finset IntVector) (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (hnorm : ∀ x ∈ T, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (F : IntVector → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ D.L)
    (W : IntMatrix → ℝ) (N Cd : ℝ) (hN : 0 ≤ N) (hCd : 0 ≤ Cd)
    (Z U : ℝ) (hparam : (D.E : ℝ)^3 * Z ≤ (D.I : ℝ) * (q : ℝ) * U)
    (hcard : (T.card : ℝ) * (q : ℝ)^2 ≤ 512 * (R : ℝ)^3 * Z)
    (hcoord : ∀ x ∈ T, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hweight : ∀ x ∈ T, ∀ A ∈ F x, W A ≤ Cd * (q : ℝ)) :
    (∑ x ∈ T, ∑ A ∈ F x, W A) ≤
      512 * planeConstant * (Cd * U) * N ^ 6 / (D.I : ℝ) ^ 2 := by
  obtain ⟨t, hcube, hratio⟩ := effective_scale D q hq Z U hparam
  have hb := MatrixSpecialRankTwo.weighted_matrix_shell_le T D.L D.E D.I R q
    D.E_pos D.I_pos hR hq hprimitive D.contains D.index_eq hnorm
    F hF (fun _ A => W A) N t Cd hN hCd Z hcard hcube hweight hcoord hproj
  calc
    _ ≤ (512 * planeConstant * Cd * N ^ 6 / (D.I : ℝ) ^ 2) *
        (t ^ 2 * Z / (q : ℝ)) := hb
    _ ≤ (512 * planeConstant * Cd * N ^ 6 / (D.I : ℝ) ^ 2) * U :=
      mul_le_mul_of_nonneg_left hratio (by unfold planeConstant; positivity)
    _ = _ := by ring

end Problem355.ZeroDeterminantCount

end

end OAI

namespace OAI

set_option maxHeartbeats 1500000

noncomputable section

namespace Problem355.ZeroDeterminantCount

open Matrix PrimitiveNormal WeightedZeroPartition AuxiliaryThreeCase
open scoped BigOperators Matrix
attribute [local instance] Classical.propDecidable

private lemma sum_filter_normal {α β : Type*} (T : Finset β)
    (F : β → Finset α) (W : α → ℝ) (P : β → Prop) (Q : β → α → Prop) :
    (∑ x ∈ T, ∑ a ∈ (F x).filter (fun a => Q x a ∧ P x), W a) =
      ∑ x ∈ T.filter P, ∑ a ∈ (F x).filter (Q x), W a := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hp : P x <;> simp [hp]

private theorem additional_case_bound (D : RowData) (q R : ℕ) [Fact q.Prime]
    (hEq : IsUnit (D.E : ZMod q)) (B : ℕ) (P : IntVector → Prop)
    (U : ℝ) (_ : 1 ≤ U)
    (hparam : (D.E : ℝ)^3 * scoreSum q B P ≤ (D.I : ℝ) * (q : ℝ) * U)
    (T : Finset IntVector) (hBox : T ⊆ normalBox (2 * B)) (hP : ∀ x ∈ T, P x)
    (hR : 0 < R)
    (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (_ : ∀ x ∈ T, ∀ i, x i ≠ 0)
    (hnorm : ∀ x ∈ T, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (F : IntVector → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ D.L)
    (W : IntMatrix → ℝ) (N Ca Cg Cd : ℝ)
    (hN : 0 ≤ N) (_ : 0 ≤ Ca) (hCg : 0 ≤ Cg) (_ : 0 ≤ Cd)
    (hcoord : ∀ x ∈ T, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (_ : ∀ x ∈ T, ∀ A ∈ F x, 0 ≤ W A)
    (_ : ∀ x ∈ T, ∀ A ∈ F x, 0 < W A →
      ∃ C : Set (Fin 3 → ZMod q), AuxiliaryCap.IsCap C ∧
        ∀ i, residueColumns q A i ∈ C)
    (_ : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (residueColumns q A) → W A ≤ Ca)
    (_ : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (residueColumns q A) →
      0 < W A → (D.h : ℝ) < 4 * ‖toEuclidean x‖)
    (hwall : ∀ x ∈ T, ∀ A ∈ F x, W A ≤ Cg * (q : ℝ) ^ 2)
    (_ : ∀ x ∈ T, ∀ A ∈ F x,
      (∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j) →
      W A ≤ Cd * (q : ℝ)) (p : Fin 3) :
    (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A =>
      EqualPair (residueColumns q A) p ∧
        ¬ ExceptionalVector (fun i => (x i : ZMod q)) p), W A) ≤
    125 * planeConstant * (Cg * U) * N ^ 6 / (D.I : ℝ) ^ 2 := by
  let T' := T.filter (fun x => ¬ ExceptionalVector (fun i => (x i : ZMod q)) p)
  let F' := fun x => (F x).filter (fun A => EqualPair (residueColumns q A) p)
  have hij : (columnPair p).1 ≠ (columnPair p).2 := by
    fin_cases p <;> decide
  have hspan : ∀ x ∈ T', ¬ ∃ a : ZMod q,
      (fun s => (x s : ZMod q)) =
        a • PlaneFunctional.coordinateDifference (columnPair p).1 (columnPair p).2 := by
    intro x hx he
    apply (Finset.mem_filter.mp hx).2
    obtain ⟨a, ha⟩ := he
    apply Submodule.mem_span_singleton.mpr
    refine ⟨a, ?_⟩
    rw [ha]
    congr 1
    ext t
    simp only [PlaneFunctional.coordinateDifference, Pi.single_apply, Pi.sub_apply]
    split_ifs <;> rfl
  have hcard := scoreSum_card q B P T' (R : ℝ) (Nat.cast_nonneg R)
    (by intro x hx; exact hBox (Finset.mem_filter.mp hx).1)
    (fun x hx => hP x (Finset.mem_filter.mp hx).1)
    (fun x hx => (hnorm x (Finset.mem_filter.mp hx).1).2.le)
  have hb := additional_shell_le D q hEq (scoreSum q B P) U hparam
    (columnPair p).1 (columnPair p).2
    hij T' (fun x hx => hprimitive x (Finset.mem_filter.mp hx).1) hspan F'
    (fun x hx A hA => hF x A (Finset.mem_filter.mp hA).1) W (R : ℝ) N Cg
    (by exact_mod_cast hR) hN hCg
    (fun x hx => ⟨(hnorm x (Finset.mem_filter.mp hx).1).1,
      (hnorm x (Finset.mem_filter.mp hx).1).2.le⟩)
    (fun x hx A hA s => congrFun (Finset.mem_filter.mp hA).2 s)
    (fun x hx A hA => hcoord x (Finset.mem_filter.mp hx).1 A (Finset.mem_filter.mp hA).1)
    (fun x hx A hA => hproj x (Finset.mem_filter.mp hx).1 A (Finset.mem_filter.mp hA).1)
    (fun x hx A hA => hwall x (Finset.mem_filter.mp hx).1 A (Finset.mem_filter.mp hA).1) hcard
  calc
    _ = ∑ x ∈ T', ∑ A ∈ F' x, W A := by
      simp only [T', F', Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hp : ExceptionalVector (fun i => (x i : ZMod q)) p
      · simp [hp]
      · simp [hp]
    _ ≤ _ := hb

private theorem special_case_bound (D : RowData) (q R : ℕ) [Fact q.Prime]
    (_ : IsUnit (D.E : ZMod q)) (B : ℕ) (P : IntVector → Prop)
    (U : ℝ) (_ : 1 ≤ U)
    (hparam : (D.E : ℝ)^3 * scoreSum q B P ≤ (D.I : ℝ) * (q : ℝ) * U)
    (T : Finset IntVector) (hBox : T ⊆ normalBox (2 * B)) (hP : ∀ x ∈ T, P x)
    (hR : 0 < R)
    (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (_ : ∀ x ∈ T, ∀ i, x i ≠ 0)
    (hnorm : ∀ x ∈ T, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (F : IntVector → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ D.L)
    (W : IntMatrix → ℝ) (N Ca Cg Cd : ℝ)
    (hN : 0 ≤ N) (_ : 0 ≤ Ca) (_ : 0 ≤ Cg) (hCd : 0 ≤ Cd)
    (hcoord : ∀ x ∈ T, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (_ : ∀ x ∈ T, ∀ A ∈ F x, 0 ≤ W A)
    (_ : ∀ x ∈ T, ∀ A ∈ F x, 0 < W A →
      ∃ C : Set (Fin 3 → ZMod q), AuxiliaryCap.IsCap C ∧
        ∀ i, residueColumns q A i ∈ C)
    (_ : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (residueColumns q A) → W A ≤ Ca)
    (_ : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (residueColumns q A) →
      0 < W A → (D.h : ℝ) < 4 * ‖toEuclidean x‖)
    (_ : ∀ x ∈ T, ∀ A ∈ F x, W A ≤ Cg * (q : ℝ) ^ 2)
    (hwdist : ∀ x ∈ T, ∀ A ∈ F x,
      (∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j) →
      W A ≤ Cd * (q : ℝ)) (p : Fin 3) :
    (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A =>
      EqualPair (residueColumns q A) p ∧
        ExceptionalVector (fun i => (x i : ZMod q)) p ∧
        ∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j), W A) ≤
    512 * planeConstant * (Cd * U) * N ^ 6 / (D.I : ℝ) ^ 2 := by
  let T' := T.filter (fun x => ExceptionalVector (fun i => (x i : ZMod q)) p)
  let F' := fun x => (F x).filter (fun A => EqualPair (residueColumns q A) p ∧
    ∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j)
  let l : Fin 3 := ![2, 1, 0] p
  have hli : l ≠ (columnPair p).1 := by fin_cases p <;> decide
  have hlj : l ≠ (columnPair p).2 := by fin_cases p <;> decide
  have hcard := scoreSum_special_card q B P T' (R : ℝ) (Nat.cast_nonneg R)
    (by intro x hx; exact hBox (Finset.mem_filter.mp hx).1)
    (fun x hx => hP x (Finset.mem_filter.mp hx).1)
    (fun x hx => (hnorm x (Finset.mem_filter.mp hx).1).2.le)
    (columnPair p).1 (columnPair p).2 l hli hlj
    (fun x hx => (Finset.mem_filter.mp hx).2)
  have hb := special_shell_le D q R (Fact.out : q.Prime).pos hR T'
    (fun x hx => hprimitive x (Finset.mem_filter.mp hx).1)
    (fun x hx => hnorm x (Finset.mem_filter.mp hx).1) F'
    (fun x A hA => hF x A (Finset.mem_filter.mp hA).1) W N Cd hN hCd
    (scoreSum q B P) U hparam hcard
    (fun x hx A hA => hcoord x (Finset.mem_filter.mp hx).1 A (Finset.mem_filter.mp hA).1)
    (fun x hx A hA => hproj x (Finset.mem_filter.mp hx).1 A (Finset.mem_filter.mp hA).1)
    (fun x hx A hA => hwdist x (Finset.mem_filter.mp hx).1 A
      (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2.2)
  have heq : (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A =>
      EqualPair (residueColumns q A) p ∧
        ExceptionalVector (fun i => (x i : ZMod q)) p ∧
        ∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j), W A) =
      ∑ x ∈ T', ∑ A ∈ F' x, W A := by
    simp only [T', F', Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hp : ExceptionalVector (fun i => (x i : ZMod q)) p
    · simp [hp]
    · simp [hp]
  rw [heq]
  exact hb

private theorem combine_case_bounds (D : RowData) (q : ℕ) [Fact q.Prime]
    (T : Finset IntVector) (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (F : IntVector → Finset IntMatrix) (W : IntMatrix → ℝ) (N Ca Cg Cd : ℝ)
    (hW : ∀ x ∈ T, ∀ A ∈ F x, 0 ≤ W A)
    (hcap : ∀ x ∈ T, ∀ A ∈ F x, 0 < W A →
      ∃ C : Set (Fin 3 → ZMod q), AuxiliaryCap.IsCap C ∧
        ∀ i, residueColumns q A i ∈ C)
    (haff : (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A => AffineIndependent (ZMod q)
      (A.map (Int.castRingHom (ZMod q))).col), W A) ≤
      131072 * planeConstant * Ca * N ^ 6 / (D.I : ℝ) ^ 2)
    (hadd : ∀ p : Fin 3,
      (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A => EqualPair (residueColumns q A) p ∧
        ¬ ExceptionalVector (fun i => (x i : ZMod q)) p), W A) ≤
      125 * planeConstant * Cg * N ^ 6 / (D.I : ℝ) ^ 2)
    (hspecial : ∀ p : Fin 3,
      (∑ x ∈ T, ∑ A ∈ (F x).filter (fun A => EqualPair (residueColumns q A) p ∧
        ExceptionalVector (fun i => (x i : ZMod q)) p ∧
        ∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j), W A) ≤
      512 * planeConstant * Cd * N ^ 6 / (D.I : ℝ) ^ 2) :
    (∑ x ∈ T, ∑ A ∈ F x, W A) ≤
      (131072 * Ca + 3 * (125 * Cg + 512 * Cd)) * planeConstant * N ^ 6 /
        (D.I : ℝ) ^ 2 := by
  let faff := fun x => ∑ A ∈ (F x).filter
    (fun A => AffineIndependent (ZMod q) (residueColumns q A)), W A
  let fadd := fun p x => ∑ A ∈ (F x).filter (fun A =>
    EqualPair (residueColumns q A) p ∧
      ¬ ExceptionalVector (fun i => (x i : ZMod q)) p), W A
  let fspecial := fun p x => ∑ A ∈ (F x).filter (fun A =>
    EqualPair (residueColumns q A) p ∧
      ExceptionalVector (fun i => (x i : ZMod q)) p ∧
      ∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j), W A
  have hpoint (x : IntVector) (hx : x ∈ T) :
      (∑ A ∈ F x, W A) ≤ faff x + ∑ p : Fin 3, (fadd p x + fspecial p x) := by
    have hh := matrix_sum_le_three_case_sums q x (hprimitive x hx) (F x) W
      (hW x hx) (hcap x hx)
    simpa only [faff, fadd, fspecial, exceptionalVector_reduction] using hh
  have haff' : (∑ x ∈ T, faff x) ≤
      131072 * planeConstant * Ca * N ^ 6 / (D.I : ℝ) ^ 2 := by
    calc
      _ = ∑ x ∈ T, ∑ A ∈ (F x).filter (fun A => AffineIndependent (ZMod q)
          (A.map (Int.castRingHom (ZMod q))).col), W A := by
        apply Finset.sum_congr rfl
        intro x hx
        apply Finset.sum_congr
        · apply Finset.filter_congr
          intro A hA
          rfl
        · intro A hA
          rfl
      _ ≤ _ := haff
  calc
    (∑ x ∈ T, ∑ A ∈ F x, W A) ≤
        ∑ x ∈ T, (faff x + ∑ p : Fin 3, (fadd p x + fspecial p x)) :=
      Finset.sum_le_sum hpoint
    _ = (∑ x ∈ T, faff x) + ∑ p : Fin 3,
        ((∑ x ∈ T, fadd p x) + (∑ x ∈ T, fspecial p x)) := by
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.sum_add_distrib]
    _ ≤ (131072 * planeConstant * Ca * N ^ 6 / (D.I : ℝ) ^ 2) +
        ∑ _p : Fin 3, ((125 * planeConstant * Cg * N ^ 6 / (D.I : ℝ) ^ 2) +
          (512 * planeConstant * Cd * N ^ 6 / (D.I : ℝ) ^ 2)) := by
      apply add_le_add haff'
      exact Finset.sum_le_sum fun p _ => add_le_add (hadd p) (hspecial p)
    _ = _ := by simp; ring

theorem combined_shell_le (D : RowData) (q R : ℕ) [Fact q.Prime]
    (hEq : IsUnit (D.E : ZMod q)) (B : ℕ) (P : IntVector → Prop)
    (U : ℝ) (hU : 1 ≤ U)
    (hparam : (D.E : ℝ)^3 * scoreSum q B P ≤ (D.I : ℝ) * (q : ℝ) * U)
    (T : Finset IntVector) (hBox : T ⊆ normalBox (2 * B)) (hP : ∀ x ∈ T, P x)
    (hR : 0 < R)
    (hprimitive : ∀ x ∈ T, IsPrimitive x)
    (hnonzero : ∀ x ∈ T, ∀ i, x i ≠ 0)
    (hnorm : ∀ x ∈ T, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (F : IntVector → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ i, A i ∈ D.L)
    (W : IntMatrix → ℝ) (N Ca Cg Cd : ℝ)
    (hN : 0 ≤ N) (hCa : 0 ≤ Ca) (hCg : 0 ≤ Cg) (hCd : 0 ≤ Cd)
    (hcoord : ∀ x ∈ T, ∀ A ∈ F x, ∀ i j, |(A i j : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hW : ∀ x ∈ T, ∀ A ∈ F x, 0 ≤ W A)
    (hcap : ∀ x ∈ T, ∀ A ∈ F x, 0 < W A →
      ∃ C : Set (Fin 3 → ZMod q), AuxiliaryCap.IsCap C ∧
        ∀ i, residueColumns q A i ∈ C)
    (hwaff : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (residueColumns q A) → W A ≤ Ca)
    (hexclude : ∀ x ∈ T, ∀ A ∈ F x,
      AffineIndependent (ZMod q) (residueColumns q A) →
      0 < W A → (D.h : ℝ) < 4 * ‖toEuclidean x‖)
    (hwall : ∀ x ∈ T, ∀ A ∈ F x, W A ≤ Cg * (q : ℝ) ^ 2)
    (hwdist : ∀ x ∈ T, ∀ A ∈ F x,
      (∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j) →
      W A ≤ Cd * (q : ℝ)) :
    (∑ x ∈ T, ∑ A ∈ F x, W A) ≤
      (131072 * Ca + 3 * (125 * Cg + 512 * Cd)) * planeConstant * N ^ 6 /
        (D.I : ℝ) ^ 2 * U := by
  have hU₀ : 0 ≤ U := le_trans (by norm_num : (0 : ℝ) ≤ 1) hU
  have haff := affine_shell_le D q R T hR hprimitive hnorm F hF W N (Ca * U)
    hN (mul_nonneg hCa hU₀) hcoord hproj
    (fun x hx a ha hi => (hwaff x hx a ha hi).trans (le_mul_of_one_le_right hCa hU))
    hexclude
  have hadd := additional_case_bound D q R hEq B P U hU hparam T hBox hP
    hR hprimitive hnonzero hnorm F hF W N Ca Cg Cd hN hCa hCg hCd
    hcoord hproj hW hcap hwaff hexclude hwall hwdist
  have hspecial := special_case_bound D q R hEq B P U hU hparam T hBox hP
    hR hprimitive hnonzero hnorm F hF W N Ca Cg Cd hN hCa hCg hCd
    hcoord hproj hW hcap hwaff hexclude hwall hwdist
  refine (combine_case_bounds D q T hprimitive F W N (Ca * U) (Cg * U) (Cd * U)
    hW hcap haff hadd hspecial).trans ?_
  apply le_of_eq
  ring

end Problem355.ZeroDeterminantCount

end

end OAI

namespace OAI

set_option maxHeartbeats 1500000

noncomputable section
namespace Problem355.ZeroGlobalCount

open Matrix PrimitiveNormal ZeroDeterminantCount
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def countConstant (Ca Cg Cd : ℝ) : ℝ :=
  4 * (131072 * Ca + 3 * (125 * Cg + 512 * Cd)) * planeConstant

lemma countConstant_nonneg {Ca Cg Cd : ℝ}
    (ha : 0 ≤ Ca) (hg : 0 ≤ Cg) (hd : 0 ≤ Cd) :
    0 ≤ countConstant Ca Cg Cd := by
  unfold countConstant planeConstant
  positivity

theorem weighted_count_le_log
    (D : RowData) (q N : ℕ) [Fact q.Prime]
    (hN : 1 ≤ N) (hEq : IsUnit (D.E : ZMod q))
    (P : IntVector → Prop) (A : ℝ) (hA : 1 ≤ A)
    (hparam : (D.E : ℝ)^3 * scoreSum q N P ≤ (D.I : ℝ) * (q : ℝ) * A)
    (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (hP : ∀ a ∈ S, ∀ x, a *ᵥ x = 0 → P x)
    (W : Matrix (Fin 3) (Fin 3) ℤ → ℝ)
    (Ca Cg Cd : ℝ) (hCa : 0 ≤ Ca) (hCg : 0 ≤ Cg) (hCd : 0 ≤ Cd)
    (hW : ∀ A ∈ S, 0 ≤ W A)
    (hdet : ∀ A ∈ S, A.det = 0)
    (hrows : ∀ A ∈ S, ∀ i, A i ∈ D.L)
    (hheight : ∀ A ∈ S, ∀ i, A 2 i ≠ 0)
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ (2 * N : ℕ))
    (hcap : ∀ A ∈ S, 0 < W A → ∃ T : Set (Fin 3 → ZMod q),
      AuxiliaryCap.IsCap T ∧ ∀ i, (A.map (Int.castRingHom (ZMod q))).col i ∈ T)
    (haffine : ∀ A ∈ S,
      AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col → W A ≤ Ca)
    (hwide : ∀ A ∈ S, W A ≤ Cg * (q : ℝ) ^ 2)
    (hdistinct : ∀ A ∈ S,
      (∃ i j : Fin 3, (A.map (Int.castRingHom (ZMod q))).col i ≠
        (A.map (Int.castRingHom (ZMod q))).col j) →
      W A ≤ Cd * (q : ℝ))
    (hexclude : ∀ A ∈ S, ∀ x : Fin 3 → ℤ, IsPrimitive x → A *ᵥ x = 0 →
      AffineIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).col →
      0 < W A → (D.h : ℝ) < 4 * ‖toEuclidean x‖) :
    (∑ A ∈ S, W A) ≤ countConstant Ca Cg Cd * (N : ℝ) ^ 6 /
      (D.I : ℝ) ^ 2 * (Real.log (4 * (N : ℝ)) / Real.log 2) * A := by
  classical
  let K : ℝ := (131072 * Ca + 3 * (125 * Cg + 512 * Cd)) *
    planeConstant * (N : ℝ) ^ 6 / (D.I : ℝ) ^ 2 * A
  have hA₀ : 0 ≤ A := le_trans (by norm_num : (0 : ℝ) ≤ 1) hA
  have hK : 0 ≤ K := by dsimp [K, planeConstant]; positivity
  have htotal := PrimitiveNormal.weighted_count_le_log_of_normal_shell_bound
    S W hW hdet hheight hproj (2 * N) (by omega)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hbound) hK
  have hshell : ∀ i : ℕ,
      ∑ x ∈ (normalBox (2 * N)).filter (fun x =>
        (2 : ℝ) ^ i ≤ ‖toEuclidean x‖ ∧ ‖toEuclidean x‖ < 2 ^ (i + 1)),
        ∑ A ∈ S.filter (fun A => A *ᵥ x = 0), W A ≤ K := by
    intro i
    let T₀ := (normalBox (2 * N)).filter (fun x =>
      (2 : ℝ) ^ i ≤ ‖toEuclidean x‖ ∧ ‖toEuclidean x‖ < 2 ^ (i + 1))
    let T := T₀.filter P
    let F := fun x => S.filter (fun a => a *ᵥ x = 0)
    have hcut : (∑ x ∈ T₀, ∑ a ∈ F x, W a) =
        ∑ x ∈ T, ∑ a ∈ F x, W a := by
      symm
      apply Finset.sum_subset (Finset.filter_subset P T₀)
      intro x hx hxe
      refine Finset.sum_eq_zero fun a ha => ?_
      obtain ⟨haS, ha0⟩ := Finset.mem_filter.mp ha
      exact (hxe (Finset.mem_filter.mpr ⟨hx, hP a haS x ha0⟩)).elim
    have hBox : T ⊆ normalBox (2 * N) := by
      intro x hx
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    have hp : ∀ x ∈ T, IsPrimitive x :=
      fun x hx => ((mem_normalBox _ x).mp (hBox hx)).1
    have hxne : ∀ x ∈ T, ∀ j, x j ≠ 0 :=
      fun x hx => ((mem_normalBox _ x).mp (hBox hx)).2.1
    have hn : ∀ x ∈ T, ((2 ^ i : ℕ) : ℝ) ≤ ‖toEuclidean x‖ ∧
        ‖toEuclidean x‖ < 2 * ((2 ^ i : ℕ) : ℝ) := by
      intro x hx
      have hh := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      simpa only [Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_comm] using hh
    have hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ j, A j ∈ D.L := by
      intro x A hA
      exact ⟨(Finset.mem_filter.mp hA).2, hrows A (Finset.mem_filter.mp hA).1⟩
    have hc : ∀ x ∈ T, ∀ A ∈ F x, ∀ j k, |(A j k : ℝ)| ≤ 2 * (N : ℝ) := by
      intro x hx A hA j k
      exact_mod_cast hbound A (Finset.mem_filter.mp hA).1 j k
    have hpr : ∀ x ∈ T, ∀ A ∈ F x, ∃ s t : Fin 3,
        A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
        PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t := by
      intro x hx A hA
      have ha := (Finset.mem_filter.mp hA).1
      exact ⟨0, 1, hheight A ha 0, hheight A ha 1, hproj A ha 0 1 (by decide)⟩
    change (∑ x ∈ T₀, ∑ a ∈ F x, W a) ≤ K
    rw [hcut]
    exact ZeroDeterminantCount.combined_shell_le D q (2 ^ i) hEq N P A hA hparam
      T hBox (fun x hx => (Finset.mem_filter.mp hx).2)
      (pow_pos (by decide) _) hp hxne hn F hF W (N : ℝ) Ca Cg Cd
      (Nat.cast_nonneg _) hCa hCg hCd
      hc hpr
      (fun x hx A hA => hW A (Finset.mem_filter.mp hA).1)
      (fun x hx A hA hw => hcap A (Finset.mem_filter.mp hA).1 hw)
      (fun x hx A hA ha => haffine A (Finset.mem_filter.mp hA).1 ha)
      (fun x hx A hA ha hw => hexclude A (Finset.mem_filter.mp hA).1 x
        (hp x hx) (Finset.mem_filter.mp hA).2 ha hw)
      (fun x hx A hA => hwide A (Finset.mem_filter.mp hA).1)
      (fun x hx A hA hne => hdistinct A (Finset.mem_filter.mp hA).1 hne)
  have hb := htotal hshell
  convert hb using 1 ; dsimp [K, countConstant] ; push_cast ; ring_nf

end Problem355.ZeroGlobalCount

end

end OAI

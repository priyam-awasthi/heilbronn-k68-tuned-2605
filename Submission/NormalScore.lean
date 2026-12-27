/- Copyright (c) 2026 Alex "pumpkinhe4d" Lipkinz with OpenAI Codex.
   Licensed under Apache-2.0. See LICENSE and NOTICE. -/
import Submission.GiraudinShellGeometry

/-! A summable majorant for the counts of primitive normals.
Each exceptional residue line has an extra factor q² in this majorant.
The number of normals on that line in a shell saves the same factor.
The predicate on normals can depend on all source columns. -/

namespace OAI

noncomputable section

namespace Problem355.PrimitiveNormal

open scoped BigOperators

set_option maxHeartbeats 1500000

private abbrev ScoreIndex := Fin 3 × Fin 3 × Fin 3

private def onScoreLine (q : ℕ) (p : ScoreIndex) (x : Fin 3 → ℤ) : Prop :=
  p.2.2 ≠ p.1 ∧ p.2.2 ≠ p.2.1 ∧
  (fun t => (x t : ZMod q)) ∈ Submodule.span (ZMod q)
    {Pi.single p.1 (1 : ZMod q) - Pi.single p.2.1 1}

private def scoreNumerator (q : ℕ) (x : Fin 3 → ℤ) : ℝ := by
  classical
  exact 1 + ∑ p : ScoreIndex, if onScoreLine q p x then (q : ℝ) ^ 2 else 0

/-- The box size is carried along as a parameter. Inside the box the
weight depends only on the direction and the auxiliary modulus. -/
def score (q N : ℕ) (x : Fin 3 → ℤ) : ℝ :=
  scoreNumerator q x / ‖toEuclidean x‖ ^ 3

/-- The total weight of the primitive normals satisfying the source condition. -/
def scoreSum (q N : ℕ) (P : (Fin 3 → ℤ) → Prop) : ℝ := by
  classical
  exact ∑ x ∈ normalBox (2 * N), if P x then score q N x else 0

theorem scoreSum_eq (q N : ℕ) (P : (Fin 3 → ℤ) → Prop) [DecidablePred P] :
    scoreSum q N P = ∑ x ∈ normalBox (2 * N), if P x then score q N x else 0 := by
  unfold scoreSum
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : P x <;> simp [hx]

private lemma one_le_scoreNumerator (q : ℕ) (x : Fin 3 → ℤ) :
    1 ≤ scoreNumerator q x := by
  unfold scoreNumerator
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => by
    split_ifs <;> positivity)

private lemma sq_le_scoreNumerator (q : ℕ) (x : Fin 3 → ℤ)
    (p : ScoreIndex) (hp : onScoreLine q p x) :
    (q : ℝ)^2 ≤ scoreNumerator q x := by
  classical
  unfold scoreNumerator
  have hs := Finset.single_le_sum (s := Finset.univ)
    (f := fun a : ScoreIndex => if onScoreLine q a x then (q : ℝ)^2 else 0)
    (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ p)
  rw [if_pos hp] at hs
  exact hs.trans (le_add_of_nonneg_left (by norm_num))

theorem score_nonneg (q N : ℕ) (x : Fin 3 → ℤ) : 0 ≤ score q N x :=
  div_nonneg (zero_le_one.trans (one_le_scoreNumerator q x)) (by positivity)

theorem scoreSum_nonneg (q N : ℕ) (P : (Fin 3 → ℤ) → Prop) : 0 ≤ scoreSum q N P := by
  classical
  rw [scoreSum_eq]
  exact Finset.sum_nonneg (fun x _ => by
    split_ifs <;> first | exact score_nonneg q N x | exact le_rfl)

private theorem score_clear (q N : ℕ) (x : Fin 3 → ℤ) (hx : x ∈ normalBox (2 * N)) :
    ‖toEuclidean x‖ ^ 3 * score q N x = scoreNumerator q x := by
  have hp : 0 < ‖toEuclidean x‖ := lt_of_lt_of_le zero_lt_one (normalBox_norm_bounds hx).1
  unfold score
  rw [mul_comm, div_mul_cancel₀ _ (pow_pos hp 3).ne']

private theorem scoreSum_count (q N : ℕ) (P : (Fin 3 → ℤ) → Prop)
    (T : Finset (Fin 3 → ℤ)) (R : ℝ) (hR : 0 ≤ R) (hT : T ⊆ normalBox (2 * N))
    (hP : ∀ x ∈ T, P x) (hb : ∀ x ∈ T, ‖toEuclidean x‖ ≤ 2 * R)
    (c M : ℝ) (hc : 8 ≤ c) (hM : ∀ x ∈ T, M ≤ scoreNumerator q x) :
    (T.card : ℝ) * M ≤ c * R^3 * scoreSum q N P := by
  classical
  have hsub : (∑ x ∈ T, score q N x) ≤ scoreSum q N P := by
    rw [scoreSum_eq, ← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => Finset.mem_filter.mpr ⟨hT hx, hP x hx⟩)
      (fun x _ _ => score_nonneg q N x)
  have hc' : 0 ≤ c := le_trans (by norm_num : (0 : ℝ) ≤ 8) hc
  calc
    (T.card : ℝ) * M = ∑ _x ∈ T, M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ T, c * R^3 * score q N x := by
      apply Finset.sum_le_sum
      intro x hx
      have hh : ‖toEuclidean x‖ ^ 3 ≤ c * R ^ 3 := calc
        _ ≤ (2 * R)^3 := pow_le_pow_left₀ (norm_nonneg _) (hb x hx) 3
        _ = 8 * R^3 := by ring
        _ ≤ c * R^3 := mul_le_mul_of_nonneg_right hc (by positivity)
      exact (hM x hx).trans ((score_clear q N x (hT hx)).symm.le.trans
        (mul_le_mul_of_nonneg_right hh (score_nonneg q N x)))
    _ = c * R^3 * ∑ x ∈ T, score q N x := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsub (by positivity)

theorem scoreSum_card (q N : ℕ) (P : (Fin 3 → ℤ) → Prop)
    (T : Finset (Fin 3 → ℤ)) (R : ℝ) (hR : 0 ≤ R) (hT : T ⊆ normalBox (2 * N))
    (hP : ∀ x ∈ T, P x) (hb : ∀ x ∈ T, ‖toEuclidean x‖ ≤ 2 * R) :
    (T.card : ℝ) ≤ 125 * R^3 * scoreSum q N P := by
  simpa only [mul_one] using scoreSum_count q N P T R hR hT hP hb 125 1 (by norm_num)
    (fun x _ => one_le_scoreNumerator q x)

theorem scoreSum_special_card (q N : ℕ) (P : (Fin 3 → ℤ) → Prop)
    (T : Finset (Fin 3 → ℤ)) (R : ℝ) (hR : 0 ≤ R) (hT : T ⊆ normalBox (2 * N))
    (hP : ∀ x ∈ T, P x) (hb : ∀ x ∈ T, ‖toEuclidean x‖ ≤ 2 * R)
    (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j)
    (hline : ∀ x ∈ T, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1}) :
    (T.card : ℝ) * (q : ℝ)^2 ≤ 512 * R^3 * scoreSum q N P :=
  scoreSum_count q N P T R hR hT hP hb 512 ((q : ℝ)^2) (by norm_num)
    (fun x hx => sq_le_scoreNumerator q x (i,j,k) ⟨hki, hkj, hline x hx⟩)

/-!
A divisibility restriction in one coordinate saves the full divisor,
even on the exceptional lines. Let σ be the sum of the three coordinates.
A line has one coordinate divisible by q and σ divisible by q.
For the distinguished coordinate k and a second coordinate j, the triple
(x k, x j, σ) determines x. When the divisibility restrictions fall on
the same coordinate, their moduli are coprime and multiply.
-/

private def smallMultiples (H : ℝ) (d : ℕ) : Finset ℤ :=
  (Finset.Icc (-(⌊H / (d : ℝ)⌋₊ : ℤ)) (⌊H / (d : ℝ)⌋₊ : ℤ)).image
    (fun n => (d : ℤ) * n)

private lemma mem_smallMultiples {H : ℝ} {d : ℕ} {a : ℤ}
    (hd : 0 < d) (ha : (d : ℤ) ∣ a) (hb : |(a : ℝ)| ≤ H) :
    a ∈ smallMultiples H d := by
  obtain ⟨n, rfl⟩ := ha
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  refine Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr (abs_le.mp ?_), rfl⟩
  apply LatticeBox.int_abs_le_floor
  apply (le_div_iff₀ hdR).mpr
  rw [mul_comm]
  simpa only [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg hdR.le] using hb

private lemma smallMultiples_card {H : ℝ} {d : ℕ} (hH : 0 ≤ H) (hd : 0 < d) :
    ((smallMultiples H d).card : ℝ) * (d : ℝ) ≤ 2 * H + (d : ℝ) := by
  let n := ⌊H / (d : ℝ)⌋₊
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hn : (n : ℝ) * (d : ℝ) ≤ H := (le_div_iff₀ hdR).mp (Nat.floor_le (by positivity))
  have hc : (smallMultiples H d).card ≤ 2 * n + 1 := by
    unfold smallMultiples
    refine Finset.card_image_le.trans ?_
    rw [Int.card_Icc]
    dsimp [n]
    omega
  have hcR : ((smallMultiples H d).card : ℝ) ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast hc
  calc
    _ ≤ (2 * (n : ℝ) + 1) * (d : ℝ) := mul_le_mul_of_nonneg_right hcR hdR.le
    _ = 2 * ((n : ℝ) * (d : ℝ)) + (d : ℝ) := by ring
    _ ≤ _ := by linarith

private lemma two_sum_injective (k j : Fin 3) (hkj : k ≠ j) :
    Function.Injective (fun x : Fin 3 → ℤ => (x k, x j, ∑ i, x i)) := by
  intro x y he
  simp only [Prod.mk.injEq] at he
  obtain ⟨h₁, h₂, h₃⟩ := he
  funext i
  by_cases hik : i = k
  · exact hik.symm ▸ h₁
  by_cases hij : i = j
  · exact hij.symm ▸ h₂
  have cover : ∀ i k j t : Fin 3, k ≠ j → i ≠ k → i ≠ j → t ≠ i → t = k ∨ t = j := by
    decide
  have hs : (∑ t, (x t - y t)) = 0 := by rw [Finset.sum_sub_distrib, h₃, sub_self]
  have hi : (∑ t, (x t - y t)) = x i - y i := by
    apply Fintype.sum_eq_single i
    intro t ht
    rcases cover i k j t hkj hik hij ht with rfl | rfl
    · exact sub_eq_zero.mpr h₁
    · exact sub_eq_zero.mpr h₂
  exact sub_eq_zero.mp (hi.symm.trans hs)

private lemma coordinate_bound (x : Fin 3 → ℤ) {R : ℝ} (hb : ‖toEuclidean x‖ ≤ 2 * R)
    (i : Fin 3) : |(x i : ℝ)| ≤ 2 * R :=
  (LatticeBox.abs_coord_le_norm x i).trans hb

private lemma coordinate_divisor_le (x : Fin 3 → ℤ) {R : ℝ} (hb : ‖toEuclidean x‖ ≤ 2 * R)
    (i : Fin 3) (hi : x i ≠ 0) {d : ℕ} (hd : (d : ℤ) ∣ x i) : (d : ℝ) ≤ 2 * R := by
  have h : (d : ℤ) ≤ |x i| := Int.le_abs_of_dvd hi hd
  have hr : (d : ℝ) ≤ |(x i : ℝ)| := by exact_mod_cast h
  exact hr.trans (coordinate_bound x hb i)

private lemma sum_coordinate_bound (x : Fin 3 → ℤ) {R : ℝ} (hb : ‖toEuclidean x‖ ≤ 2 * R) :
    |((∑ i, x i : ℤ) : ℝ)| ≤ 6 * R := by
  rw [Int.cast_sum]
  calc
    _ ≤ ∑ i, |(x i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, 2 * R := Finset.sum_le_sum (fun i _ => coordinate_bound x hb i)
    _ = _ := by rw [Fin.sum_univ_three]; ring

private lemma three_multiples_count (q a b : ℕ) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (R : ℝ) (hR : 0 ≤ R) (hqR : (q : ℝ) ≤ 2 * R)
    (T : Finset (Fin 3 → ℤ)) (hnz : ∀ x ∈ T, ∀ i, x i ≠ 0)
    (hbound : ∀ x ∈ T, ‖toEuclidean x‖ ≤ 2 * R)
    (k j : Fin 3) (hkj : k ≠ j)
    (hak : ∀ x ∈ T, (a : ℤ) ∣ x k) (hbj : ∀ x ∈ T, (b : ℤ) ∣ x j)
    (hs : ∀ x ∈ T, (q : ℤ) ∣ ∑ i, x i) :
    (T.card : ℝ) * (a : ℝ) * (b : ℝ) * (q : ℝ) ≤ 512 * R^3 := by
  rcases T.eq_empty_or_nonempty with ht | ⟨x, hx⟩
  · rw [ht, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul, zero_mul]
    positivity
  have haR := coordinate_divisor_le x (hbound x hx) k (hnz x hx k) (hak x hx)
  have hbR := coordinate_divisor_le x (hbound x hx) j (hnz x hx j) (hbj x hx)
  let A := smallMultiples (2 * R) a
  let B := smallMultiples (2 * R) b
  let C := smallMultiples (6 * R) q
  let f := fun u : Fin 3 → ℤ => (u k, u j, ∑ i, u i)
  have hmaps : ∀ u ∈ T, f u ∈ A ×ˢ (B ×ˢ C) := by
    intro u hu
    exact Finset.mem_product.mpr ⟨mem_smallMultiples ha (hak u hu)
      (coordinate_bound u (hbound u hu) k), Finset.mem_product.mpr
      ⟨mem_smallMultiples hb (hbj u hu) (coordinate_bound u (hbound u hu) j),
        mem_smallMultiples hq (hs u hu) (sum_coordinate_bound u (hbound u hu))⟩⟩
  have hc := Finset.card_le_card_of_injOn f hmaps (two_sum_injective k j hkj).injOn
  rw [Finset.card_product, Finset.card_product] at hc
  have hcR : (T.card : ℝ) ≤ (A.card : ℝ) * ((B.card : ℝ) * (C.card : ℝ)) := by exact_mod_cast hc
  have hA : (A.card : ℝ) * (a : ℝ) ≤ 6 * R :=
    (smallMultiples_card (H := 2 * R) (by positivity) ha).trans (by linarith)
  have hB : (B.card : ℝ) * (b : ℝ) ≤ 6 * R :=
    (smallMultiples_card (H := 2 * R) (by positivity) hb).trans (by linarith)
  have hC : (C.card : ℝ) * (q : ℝ) ≤ 14 * R :=
    (smallMultiples_card (H := 6 * R) (by positivity) hq).trans (by linarith)
  calc
    _ ≤ ((A.card : ℝ) * ((B.card : ℝ) * (C.card : ℝ))) * (a : ℝ) * (b : ℝ) * (q : ℝ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcR (by positivity)) (by positivity)) (by positivity)
    _ = ((A.card : ℝ) * (a : ℝ)) * ((B.card : ℝ) * (b : ℝ)) *
        ((C.card : ℝ) * (q : ℝ)) := by ring
    _ ≤ (6 * R) * (6 * R) * (14 * R) :=
      mul_le_mul (mul_le_mul hA hB (by positivity) (by positivity)) hC
        (by positivity) (by positivity)
    _ = 504 * R^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private lemma score_box_count (q d : ℕ) (hq : 0 < q) (hd : 0 < d) (hcop : d.Coprime q)
    (R : ℝ) (hR : 0 ≤ R) (T : Finset (Fin 3 → ℤ))
    (hnz : ∀ x ∈ T, ∀ i, x i ≠ 0)
    (hb : ∀ x ∈ T, ‖toEuclidean x‖ ≤ 2 * R)
    (k l : Fin 3) (hdx : ∀ x ∈ T, (d : ℤ) ∣ x k)
    (hqx : ∀ x ∈ T, (q : ℤ) ∣ x l)
    (hs : ∀ x ∈ T, (q : ℤ) ∣ ∑ i, x i) :
    (d : ℝ) * ((T.card : ℝ) * (q : ℝ)^2) ≤ 512 * R^3 := by
  rcases T.eq_empty_or_nonempty with ht | ⟨x, hx⟩
  · rw [ht, Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero]
    positivity
  have hqR := coordinate_divisor_le x (hb x hx) l (hnz x hx l) (hqx x hx)
  by_cases he : k = l
  · subst l
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, k ≠ j := by
      by_cases h : k = 0
      · exact ⟨1, by rw [h]; decide⟩
      · exact ⟨0,h⟩
    have hm : ∀ y ∈ T, ((d * q : ℕ) : ℤ) ∣ y k := by
      intro y hy
      rw [Int.natCast_dvd]
      have h₁ := hdx y hy
      have h₂ := hqx y hy
      rw [Int.natCast_dvd] at h₁ h₂
      exact hcop.mul_dvd_of_dvd_of_dvd h₁ h₂
    have hu := three_multiples_count q (d*q) 1 hq (Nat.mul_pos hd hq) (by decide)
      R hR hqR T hnz hb k j hj hm (fun y _ => by simp) hs
    rw [Nat.cast_mul, Nat.cast_one, mul_one] at hu
    calc
      _ = (T.card : ℝ) * ((d : ℝ) * (q : ℝ)) * (q : ℝ) := by ring
      _ ≤ _ := hu
  · have hu := three_multiples_count q d q hq hd hq
      R hR hqR T hnz hb k l he hdx hqx hs
    calc
      _ = (T.card : ℝ) * (d : ℝ) * (q : ℝ) * (q : ℝ) := by ring
      _ ≤ _ := hu

private lemma score_line_sum_dvd (q : ℕ) (p : ScoreIndex) (x : Fin 3 → ℤ)
    (h : onScoreLine q p x) : (q : ℤ) ∣ ∑ i, x i := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Int.cast_sum]
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h.2.2
  have hz : (∑ i : Fin 3,
      (Pi.single p.1 1 - Pi.single p.2.1 1 : Fin 3 → ZMod q) i) = 0 := by
    simp [Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply]
  have hw := congrArg (fun v : Fin 3 → ZMod q => ∑ i, v i) ha
  simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hz, mul_zero] using hw.symm

open scoped Classical in
private lemma line_charge (q N d R : ℕ) (hq : 0 < q) (hd : 0 < d) (hcop : d.Coprime q)
    (T : Finset (Fin 3 → ℤ)) (hT : T ⊆ normalBox (2 * N))
    (hb : ∀ x ∈ T, ‖toEuclidean x‖ ≤ 2 * (R : ℝ)) (k : Fin 3)
    (hdx : ∀ x ∈ T, (d : ℤ) ∣ x k) (p : ScoreIndex) :
    (d : ℝ) * (∑ x ∈ T, if onScoreLine q p x then (q : ℝ)^2 else 0) ≤
      512 * (R : ℝ)^3 := by
  classical
  let S := T.filter (onScoreLine q p)
  have hnz (x) (hx : x ∈ S) : ∀ i, x i ≠ 0 :=
    ((mem_normalBox _ x).mp (hT (Finset.mem_filter.mp hx).1)).2.1
  have hl (x) (hx : x ∈ S) : onScoreLine q p x := (Finset.mem_filter.mp hx).2
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact score_box_count q d hq hd hcop (R : ℝ) (by positivity) S hnz
    (fun x hx => hb x (Finset.mem_filter.mp hx).1) k p.2.2
    (fun x hx => hdx x (Finset.mem_filter.mp hx).1)
    (fun x hx => SpecialNormals.outside_coordinate_dvd q x p.1 p.2.1 p.2.2
      (hl x hx).1 (hl x hx).2.1 (hl x hx).2.2)
    (fun x hx => score_line_sum_dvd q p x (hl x hx))

private def shellConstant : ℝ := 512 + 27 * 512

private theorem score_shell_le (q N d R : ℕ) (hq : 0 < q) (hd : 0 < d)
    (hcop : d.Coprime q) (hR : 1 ≤ R)
    (T : Finset (Fin 3 → ℤ)) (hT : T ⊆ normalBox (2 * N))
    (hlo : ∀ x ∈ T, (R : ℝ) ≤ ‖toEuclidean x‖)
    (hhi : ∀ x ∈ T, ‖toEuclidean x‖ ≤ 2 * (R : ℝ))
    (k : Fin 3) (hdx : ∀ x ∈ T, (d : ℤ) ∣ x k) :
    (d : ℝ) * (∑ x ∈ T, score q N x) ≤ shellConstant := by
  classical
  have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hnz : ∀ x ∈ T, ∀ i, x i ≠ 0 :=
    fun x hx => ((mem_normalBox _ x).mp (hT hx)).2.1
  have hc : (d : ℝ) * (T.card : ℝ) ≤ 512 * (R : ℝ)^3 := by
    simpa only [Nat.cast_one, one_pow, mul_one] using
      score_box_count 1 d (by decide) hd (by simp) (R : ℝ) (by positivity)
        T hnz hhi k k hdx (fun x _ => by simp) (fun x _ => by simp)
  have hb : (d : ℝ) * (∑ x ∈ T, scoreNumerator q x) ≤ shellConstant * (R : ℝ)^3 := by
    unfold scoreNumerator
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_comm,
      mul_add, Finset.mul_sum]
    calc
      _ ≤ 512 * (R : ℝ)^3 + ∑ _p : ScoreIndex, 512 * (R : ℝ)^3 :=
        add_le_add hc (Finset.sum_le_sum fun p _ => line_charge q N d R hq hd hcop T hT hhi k hdx p)
      _ = _ := by
        have hci : Fintype.card ScoreIndex = 27 := by
          norm_num [ScoreIndex, Fintype.card_prod]
        rw [Finset.sum_const, Finset.card_univ, hci, nsmul_eq_mul]
        norm_num [shellConstant] <;> ring
  have hpos : (0 : ℝ) < R := zero_lt_one.trans_le hRR
  apply le_of_mul_le_mul_left _ (pow_pos hpos 3)
  calc
    _ = (d : ℝ) * ∑ x ∈ T, (R : ℝ)^3 * score q N x := by rw [← Finset.mul_sum]; ring
    _ ≤ (d : ℝ) * ∑ x ∈ T, scoreNumerator q x := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro x hx
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hpos.le (hlo x hx) 3) (score_nonneg q N x)).trans
          (score_clear q N x (hT hx)).le
    _ ≤ shellConstant * (R : ℝ)^3 := hb
    _ = _ := mul_comm _ _

/-- An absolute constant for the sum of the weights over all primitive normals. -/
def scoreConstant : ℝ := 4 * shellConstant / Real.log 2

theorem scoreConstant_pos : 0 < scoreConstant := by
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  unfold scoreConstant shellConstant
  positivity

theorem score_total_coprime (q N d : ℕ) (hq : 0 < q) (hd : 0 < d)
    (hcop : d.Coprime q) (hN : 1 ≤ N) (k : Fin 3) :
    (d : ℝ) * (∑ x ∈ normalBox (2 * N),
      if (d : ℤ) ∣ x k then score q N x else 0) ≤
      scoreConstant * Real.log (4 * (N : ℝ)) := by
  classical
  let X : ℤ := 2 * N
  let W := fun x : Fin 3 → ℤ => (d : ℝ) * (if (d : ℤ) ∣ x k then score q N x else 0)
  have hW (x : Fin 3 → ℤ) : 0 ≤ W x := by
    unfold W
    apply mul_nonneg (by positivity)
    split_ifs <;> first | exact score_nonneg q N x | exact le_rfl
  have hX : (1 : ℤ) ≤ X := by dsimp [X]; omega
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hR : (1 : ℝ) ≤ 6 * (X : ℝ)^2 := by nlinarith
  have hK : 0 ≤ shellConstant := by unfold shellConstant; positivity
  have hshell : ∀ i : ℕ,
      ∑ x ∈ (normalBox X).filter (fun x =>
        (2 : ℝ)^i ≤ ‖toEuclidean x‖ ∧ ‖toEuclidean x‖ < 2 ^ (i + 1)),
        W x ≤ shellConstant := by
    intro i
    let T := (normalBox X).filter (fun x =>
      (2 : ℝ)^i ≤ ‖toEuclidean x‖ ∧ ‖toEuclidean x‖ < 2 ^ (i + 1))
    let S := T.filter (fun x => (d : ℤ) ∣ x k)
    have ht : T ⊆ normalBox X := Finset.filter_subset _ _
    have hs : S ⊆ T := Finset.filter_subset _ _
    unfold W
    rw [← Finset.mul_sum, ← Finset.sum_filter]
    refine score_shell_le q N d (2^i) hq hd hcop (Nat.one_le_pow i 2 (by decide)) S
      (fun x hx => ht (hs hx)) ?_ ?_ k (fun x hx => (Finset.mem_filter.mp hx).2)
    · intro x hx
      have hh := (Finset.mem_filter.mp (hs hx)).2.1
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
    · intro x hx
      have hh := (Finset.mem_filter.mp (hs hx)).2.2.le
      simpa only [Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_comm] using hh
  have hagg := Anisotropic.sum_le_of_single_dyadic_shell_estimates
    (normalBox X) (fun x => ‖toEuclidean x‖) W hR hK
    (fun x _ => hW x) (fun x hx => normalBox_norm_bounds hx) hshell
  rw [show (2 : ℝ) * (6 * (X : ℝ)^2) = 12 * (X : ℝ)^2 by ring] at hagg
  calc
    _ = ∑ x ∈ normalBox X, W x := by unfold W; rw [Finset.mul_sum]
    _ ≤ shellConstant * (Real.log (12 * (X : ℝ)^2) / Real.log 2) := hagg
    _ ≤ shellConstant * (4 * (Real.log (2 * (X : ℝ)) / Real.log 2)) :=
      mul_le_mul_of_nonneg_left (normal_range_log_le hXR) hK
    _ = _ := by
      unfold scoreConstant
      have hscale : 2 * (X : ℝ) = 4 * (N : ℝ) := by
        dsimp [X]
        push_cast
        ring
      rw [hscale]
      ring

theorem score_total (q N : ℕ) (hq : 0 < q) (hN : 1 ≤ N) :
    (∑ x ∈ normalBox (2 * N), score q N x) ≤ scoreConstant * Real.log (4 * (N : ℝ)) := by
  simpa using score_total_coprime q N 1 hq (by decide) (by simp) hN 0

/-- Saving r³ from divisibility of the coefficient at the exceptional field label. -/
theorem score_total_dvd (q N r : ℕ) [Fact q.Prime] (hr : 0 < r)
    (hrq : r < q) (hN : 1 ≤ N) (k : Fin 3) :
    (∑ x ∈ normalBox (2 * N), if (r : ℤ)^3 ∣ x k then score q N x else 0) ≤
      scoreConstant * Real.log (4 * (N : ℝ)) / (r : ℝ)^3 := by
  have hq := (Fact.out : q.Prime)
  have hcop : r.Coprime q := by
    rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt hr hrq
  have hs := score_total_coprime q N (r^3) hq.pos (pow_pos hr _) (Nat.Coprime.pow_left 3 hcop) hN k
  apply (le_div_iff₀ (by positivity : 0 < (r : ℝ)^3)).mpr
  rw [mul_comm]
  simpa only [Nat.cast_pow] using hs

end Problem355.PrimitiveNormal

end

end OAI

#print axioms OAI.Problem355.PrimitiveNormal.score_total
#print axioms OAI.Problem355.PrimitiveNormal.score_total_dvd

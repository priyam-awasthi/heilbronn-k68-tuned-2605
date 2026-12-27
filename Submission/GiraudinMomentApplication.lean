/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- Modified by Alex "pumpkinhe4d" Lipkinz with OpenAI Codex.
   Specialize the construction and its dependent bounds to k = 68. -/
/- Modified 2026 (K68-Tuned): stratify repeated-label minor depths over all
   three coordinates of `galoisField3Relabel` to support `M ≍ r^(199/67)` (`δ = 2/67`)
   while preserving the uniform `33 / r^3` divisor-moment budget for all `r ≥ 5`. -/
import Submission.GiraudinPrimeParameters
import Submission.GiraudinTailTransfer

namespace Heilbronn.Giraudin

/-- The event `J` in Corollary 3.4: the sampled determinant has a
representative in the short window *modulo the composite modulus*. -/
def giraudinShortDetEvent {r M : ℕ} [Fact r.Prime] (B₂ : ℕ)
    (x : Fin 3 → GaloisField r 3) (u : Fin 3 → Fin 68 → Fin M) : Prop :=
  ∃ t : ℤ, 2 * |t| ≤ ((r : ℤ) * B₂)^67 ∧
    t ≡ (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u).det
      [ZMOD (r : ℤ) * ((r : ℤ) * B₂)^67]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- Unlike an absolute bound on the sampled determinant itself, this
obstruction also excludes a small determinant of any lift of its SL orbit. -/
theorem giraudin_short_det_event_repeated_labels
    {r M : ℕ} [Fact r.Prime] (hr : 5 ≤ r) (B₂ : ℕ)
    (hQ : 600 * (68 : ℤ)^2 * (r : ℤ)^2 * M < (B₂ : ℤ))
    (x : Fin 3 → GaloisField r 3) (u : Fin 3 → Fin 68 → Fin M)
    (hJ : giraudinShortDetEvent B₂ x u) :
    x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2 := by
  by_contra! hdistinct
  obtain ⟨h01, h02, h12⟩ := hdistinct
  obtain ⟨t, ht, hmod⟩ := hJ
  let B : ℤ := (r : ℤ) * B₂
  let d := giraudinSampleDigits x (giraudinJoinFirst (u 0) (fun i v => u i.succ v))
  let P := integerDigitMatrix 68 d
  let L : Fin 3 → ℤ := fun i => if i = 2 then (r : ℤ) * M else (r : ℤ)
  let A : ℤ := 6 * (68 : ℤ)^2 * L 0 * L 1 * L 2
  have hrz : (0 : ℤ) < r := by exact_mod_cast (Fact.out : Nat.Prime r).pos
  have hB₂ : (0 : ℤ) < B₂ := lt_of_le_of_lt (by positivity) hQ
  have hB : 0 < B := mul_pos hrz hB₂
  have hrB : (r : ℤ) ∣ B := ⟨B₂, rfl⟩
  have hL (i : Fin 3) : 0 ≤ L i := by unfold L; split_ifs <;> positivity
  have hA : 0 ≤ A := by unfold A; exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hL 0)) (hL 1)) (hL 2)
  have hbase : 2 * A ≤ B - 1 := by
    have h := Heilbronn.CompositeWindow.giraudin_base_bound
      (k := 68) hrz hQ (show (r : ℤ) * B₂ = B from rfl)
    have hAeq : A = 6 * (68 : ℤ)^2 * (r : ℤ)^3 * M := by simp [A, L]; ring
    linarith only [h, hAeq, hA]
  have hc : ∀ j < 67, |P.det.coeff j| ≤ A := by
    intro j hj
    apply HeilbronnFive.determinant_coefficient_bound P L hL 68 j (by omega)
    intro i a v hv
    exact integerDigitMatrix_coeff_bound 68 d L hL
      (giraudinSampleDigits_abs_bound x _) i a v
  have hn : ¬ (r : ℤ) ∣ P.det.coeff 67 := by
    intro h
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).2 h
    rw [Heilbronn.CompositeWindow.cast_det_coeff,
      map_integerDigitMatrix x d (giraudinSampleDigits_cast x _)] at hz
    exact source_position_det_coeff_ne_zero_of_five_le r hr x h01 h02 h12 hz
  have heval : P.det.eval B = (giraudinSampleIntegerMatrix x B u).det :=
    (Polynomial.evalRingHom B).map_det P
  change t ≡ (giraudinSampleIntegerMatrix x B u).det [ZMOD (r : ℤ) * B^67] at hmod
  rw [← heval, P.det.eval_eq_sum_range' (n := 67 + (P.det.natDegree + 1))
    (by omega)] at hmod
  exact (not_lt_of_ge ht) (Heilbronn.CompositeWindow.exclude_of_coefficients B r A
    67 P.det.natDegree P.det.coeff hB hrB hbase hc hn t hmod)

#print axioms Heilbronn.Giraudin.giraudin_short_det_event_repeated_labels

/-- Convert the double sum from `giraudin_sample_depth_moment_le_actual_joint_tails`
into the `(r^i) * (q/M^2)^j * (1/r)^(2*(i-j-1))` form. -/
private lemma actual_joint_tail_rewrite {r q M NP : ℕ}
    (hM : 0 < M) (hr : 0 < r) :
    (∑ i ∈ Finset.range NP, ∑ j ∈ Finset.range 68,
      ((r : ℝ)^i * (q : ℝ)^j) *
        ((((1 / (M : ℚ))^(2 * j) *
          (1 / (r : ℚ))^(2 * (i - j - 1))) : ℚ) : ℝ)) =
    ∑ j ∈ Finset.range 68, ∑ i ∈ Finset.range NP,
      (r : ℝ)^i * ((q : ℝ) / (M : ℝ)^2)^j *
        (1 / (r : ℝ))^(2 * (i - j - 1)) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp
  ring

/-- General conditional divisor-moment upper bound parameterized by the
growth-series bound `G` on `∑_{j<68} (r*q/M^2)^j`. -/
theorem giraudin_actual_sampled_moment_le_of_growth
    {r q M : ℕ} [Fact r.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField r 3) (B₂ : ℕ)
    (hM : 0 < M) (hx : x 0 ≠ 0) (hwidth : r * M < q)
    (hdiv : r ∣ M) (hB : ¬ r ∣ B₂)
    (hbase : ∑ j ∈ Finset.range 68, ((q : ℝ) / (M : ℝ)^2)^j ≤ 2)
    {G : ℝ} (hgrowth : ∑ j ∈ Finset.range 68, (((r : ℝ) * q) / (M : ℝ)^2)^j ≤ G) :
    (∑ u ∈ (Finset.univ : Finset (Fin 3 → Fin 68 → Fin M)),
      (1 / (M : ℝ)^204) *
        ((∑ i ∈ Finset.range 69,
          if i ≤ integerMatrixMinorDepth r 68
            (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) then
            (r : ℝ)^i else 0) *
         (∑ j ∈ Finset.range 68,
          if j ≤ integerMatrixMinorDepth q 68
            (giraudinSampleIntegerMatrix x ((r : ℤ) * q) u) then
            (q : ℝ)^j else 0))) ≤ 2 + 3 * (r : ℝ) * G := by
  have hr2 : 2 ≤ r := (Fact.out : Nat.Prime r).two_le
  have hrpos : 0 < r := (Fact.out : Nat.Prime r).pos
  have hmoment := giraudin_sample_depth_moment_le_actual_joint_tails
    (p := r) (q := q) (M := M) (capP := 68) (capQ := 68)
    x B₂ hM hx hwidth hdiv hB 69 68 r q (by omega) (by omega)
    (by omega) (by omega)
  have hsum_eq := actual_joint_tail_rewrite (r := r) (q := q) (M := M) (NP := 69) hM hrpos
  have hsplit :
      (∑ j ∈ Finset.range 68, ∑ i ∈ Finset.range 69,
        (r : ℝ)^i * ((q : ℝ) / (M : ℝ)^2)^j *
          (1 / (r : ℝ))^(2 * (i - j - 1))) =
      (∑ j ∈ Finset.range 68, ((q : ℝ) / (M : ℝ)^2)^j) +
        ∑ j ∈ Finset.range 68, ((q : ℝ) / (M : ℝ)^2)^j *
          ((∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)) +
            ∑ s ∈ Finset.range (69 - (j + 2)),
              (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < 68 := Finset.mem_range.mp hj
    have hrange := giraudin_moment_range_index_split
      (fun i => (r : ℝ)^i * ((q : ℝ) / (M : ℝ)^2)^j * (1 / (r : ℝ))^(2 * (i - j - 1)))
      j 69 (by omega)
    rw [hrange]
    have h0 : (r : ℝ)^0 * ((q : ℝ) / (M : ℝ)^2)^j * (1 / (r : ℝ))^(2 * (0 - j - 1)) =
        ((q : ℝ) / (M : ℝ)^2)^j := by simp
    have h1 : (∑ i ∈ Finset.range (j + 1),
        (r : ℝ)^(i + 1) * ((q : ℝ) / (M : ℝ)^2)^j * (1 / (r : ℝ))^(2 * (i + 1 - j - 1))) =
        ((q : ℝ) / (M : ℝ)^2)^j * ∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hsub : i + 1 - j - 1 = 0 := by
        have := Finset.mem_range.mp hi
        omega
      simp [hsub]
      ring
    have h2 : (∑ s ∈ Finset.range (69 - (j + 2)),
        (r : ℝ)^(j + 2 + s) * ((q : ℝ) / (M : ℝ)^2)^j *
          (1 / (r : ℝ))^(2 * (j + 2 + s - j - 1))) =
        ((q : ℝ) / (M : ℝ)^2)^j * ∑ s ∈ Finset.range (69 - (j + 2)),
          (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      have hsub : j + 2 + s - j - 1 = s + 1 := by omega
      rw [hsub]
      ring
    rw [h0, h1, h2]
    ring
  have htail :
      ∑ j ∈ Finset.range 68, ((q : ℝ) / (M : ℝ)^2)^j *
        ((∑ i ∈ Finset.range (j + 1), (r : ℝ)^(i + 1)) +
          ∑ s ∈ Finset.range (69 - (j + 2)),
            (r : ℝ)^(j + 2 + s) * (1 / (r : ℝ))^(2 * (s + 1))) ≤
      3 * (r : ℝ) * G := by
    calc
      _ ≤ ∑ j ∈ Finset.range 68,
          3 * (r : ℝ) * (((r : ℝ) * q) / (M : ℝ)^2)^j := by
        apply Finset.sum_le_sum
        intro j _
        have hi := giraudin_moment_inner_sum_le r j (69 - (j + 2)) hr2
        have hfac := giraudin_moment_weight_identity (r : ℝ) (q : ℝ) (M : ℝ) j
        calc
          _ ≤ ((q : ℝ) / (M : ℝ)^2)^j * (3 * (r : ℝ)^(j + 1)) :=
            mul_le_mul_of_nonneg_left hi (by positivity)
          _ = 3 * (((q : ℝ) / (M : ℝ)^2)^j * (r : ℝ)^(j + 1)) := by ring
          _ = 3 * (r : ℝ) * (((r : ℝ) * q) / (M : ℝ)^2)^j := by rw [hfac]; ring
      _ = 3 * (r : ℝ) * ∑ j ∈ Finset.range 68, (((r : ℝ) * q) / (M : ℝ)^2)^j := by
        rw [Finset.mul_sum]
      _ ≤ 3 * (r : ℝ) * G := mul_le_mul_of_nonneg_left hgrowth (by positivity)
  calc
    _ ≤ ∑ i ∈ Finset.range 69, ∑ j ∈ Finset.range 68,
        ((r : ℝ)^i * (q : ℝ)^j) *
          ((((1 / (M : ℚ))^(2 * j) *
            (1 / (r : ℚ))^(2 * (i - j - 1))) : ℚ) : ℝ) := hmoment
    _ = _ := hsum_eq.trans hsplit
    _ ≤ 2 + 3 * (r : ℝ) * G := add_le_add hbase htail

set_option maxRecDepth 5000 in
set_option maxHeartbeats 30000 in
/-- Outside the common-coordinate label branch, every positive source-prime
minor tail vanishes, for every choice of the sampled digits. -/
theorem giraudin_source_minor_depth_eq_zero_of_phi_ne
    {r M cap : ℕ} [Fact r.Prime]
    (x : Fin 3 → GaloisField r 3) (hx : ∀ a, x a ≠ 0) (B₂ : ℕ)
    (u : Fin 3 → Fin 68 → Fin M) (a b : Fin 3)
    (hne : Heilbronn.Encoding.galoisField3Phi r (x a) ≠
      Heilbronn.Encoding.galoisField3Phi r (x b)) :
    integerMatrixMinorDepth r cap
      (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) = 0 := by
  by_contra h
  have hle := integerFamilyDvdDepth_le r cap
    (integerMatrixMinorFamily (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u))
  change integerMatrixMinorDepth r cap (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) ≤ cap at hle
  have hpos := Nat.pos_of_ne_zero h
  have hcap := hpos.trans_le hle
  have hevent := (giraudin_actual_integer_mixed_event_iff_depths
    (p := r) (q := r) (K := 1) (j := 0) (capP := cap) (capQ := 0)
    x B₂ u hcap (Nat.le_refl 0)).2 ⟨hpos, Nat.zero_le _⟩
  exact hne (giraudin_integer_mixed_event_forces_phi_eq x hx B₂ u hevent (Nat.le_refl 1) a b)

#print axioms Heilbronn.Giraudin.giraudin_source_minor_depth_eq_zero_of_phi_ne

/-- Coordinate `v` of `galoisField3Relabel r a` on nonzero labels. -/
private noncomputable def relabelCoord (r : ℕ) [Fact r.Prime]
    (v : Fin 3) (a : NonzeroGaloisField3 r) : ZMod r :=
  (Heilbronn.Encoding.galoisField3Basis r).repr
    (Heilbronn.Encoding.galoisField3Relabel r a.1) v

private lemma positiveSourceDigits_eq_of_coord_eq {r : ℕ} [Fact r.Prime]
    (x : Fin 3 → GaloisField r 3) (hx : ∀ a, x a ≠ 0)
    (a b : Fin 3) (v : Fin 3)
    (heq : (Heilbronn.Encoding.galoisField3Basis r).repr
        (Heilbronn.Encoding.galoisField3Relabel r (x a)) v =
      (Heilbronn.Encoding.galoisField3Basis r).repr
        (Heilbronn.Encoding.galoisField3Relabel r (x b)) v) :
    positiveSourceDigits x 1 a v.val = positiveSourceDigits x 1 b v.val := by
  unfold positiveSourceDigits
  rw [source_second_coord x a (hx a) v, source_second_coord x b (hx b) v, heq]

private lemma not_dvd_sub_of_coord_ne {r : ℕ} [Fact r.Prime]
    (x : Fin 3 → GaloisField r 3) (hx : ∀ a, x a ≠ 0)
    (a b : Fin 3) (v : Fin 3)
    (hne : (Heilbronn.Encoding.galoisField3Basis r).repr
        (Heilbronn.Encoding.galoisField3Relabel r (x a)) v ≠
      (Heilbronn.Encoding.galoisField3Basis r).repr
        (Heilbronn.Encoding.galoisField3Relabel r (x b)) v) :
    ¬ (r : ℤ) ∣ (positiveSourceDigits x 1 b v.val - positiveSourceDigits x 1 a v.val) := by
  intro hd
  have hz : ((positiveSourceDigits x 1 b v.val - positiveSourceDigits x 1 a v.val : ℤ) : ZMod r) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr hd
  rw [Int.cast_sub, positiveSourceDigits_cast x 1 b v.val,
    positiveSourceDigits_cast x 1 a v.val,
    source_second_coord x b (hx b) v, source_second_coord x a (hx a) v] at hz
  exact hne (sub_eq_zero.mp hz).symm

/-- For the first two rows (`i ≠ 2`), evaluation at `B = r * B₂` agrees modulo
`r^3` with the first three source digits. -/
private lemma sampleEntry_dvd_mod_cube {r M : ℕ} [Fact r.Prime]
    (x : Fin 3 → GaloisField r 3) (B₂ : ℕ) (u : Fin 3 → Fin 68 → Fin M)
    (i j : Fin 3) (hi : i ≠ 2) :
    (r : ℤ)^3 ∣
      giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u i j -
        (positiveSourceDigits x i j 0 +
          positiveSourceDigits x i j 1 * ((r : ℤ) * B₂) +
          positiveSourceDigits x i j 2 * ((r : ℤ) * B₂)^2) := by
  let B : ℤ := (r : ℤ) * B₂
  have hval : giraudinSampleIntegerMatrix x B u i j =
      ∑ v ∈ Finset.range 68, positiveSourceDigits x i j v * B^v := by
    simp only [giraudinSampleIntegerMatrix, integerDigitEvaluationMatrix, Matrix.of_apply,
      integerDigitPolynomial, Polynomial.eval_finset_sum, Polynomial.eval_monomial]
    apply Finset.sum_congr rfl
    intro v hv
    simp [giraudinSampleDigits, dif_pos (Finset.mem_range.mp hv), hi]
  rw [hval, show (68 : ℕ) = 3 + 65 by decide, Finset.sum_range_add]
  have hhead : (∑ v ∈ Finset.range 3, positiveSourceDigits x i j v * B^v) =
      positiveSourceDigits x i j 0 +
        positiveSourceDigits x i j 1 * B +
        positiveSourceDigits x i j 2 * B^2 := by
    simp [Finset.sum_range_succ, pow_zero, pow_one]
  rw [hhead, add_sub_cancel_left]
  apply Finset.dvd_sum
  intro t _
  have hpow : (r : ℤ)^3 ∣ B^(3 + t) := by
    rw [pow_add]
    refine dvd_mul_of_dvd_left ?_ _
    dsimp [B]
    rw [mul_pow]
    exact dvd_mul_right _ _
  exact dvd_mul_of_dvd_right hpow _

private lemma minor_dvd_second_diff {r M : ℕ} [Fact r.Prime]
    (x : Fin 3 → GaloisField r 3) (hx : ∀ c, x c ≠ 0) (B₂ : ℕ)
    (u : Fin 3 → Fin 68 → Fin M) (a b : Fin 3) {k : ℕ} (hk : k ≤ 3)
    (hdvd : (r : ℤ)^k ∣
      giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u 0 a *
        giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u 1 b -
      giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u 0 b *
        giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u 1 a) :
    (r : ℤ)^k ∣
      (positiveSourceDigits x 1 b 0 - positiveSourceDigits x 1 a 0) +
      (positiveSourceDigits x 1 b 1 - positiveSourceDigits x 1 a 1) * ((r : ℤ) * B₂) +
      (positiveSourceDigits x 1 b 2 - positiveSourceDigits x 1 a 2) * ((r : ℤ) * B₂)^2 := by
  let B : ℤ := (r : ℤ) * B₂
  let A := giraudinSampleIntegerMatrix x B u
  let A0 : ℤ := positiveSourceDigits x 0 a 0 +
    positiveSourceDigits x 0 a 1 * B +
    positiveSourceDigits x 0 a 2 * B^2
  let ea : ℤ := positiveSourceDigits x 1 a 0 +
    positiveSourceDigits x 1 a 1 * B +
    positiveSourceDigits x 1 a 2 * B^2
  let eb : ℤ := positiveSourceDigits x 1 b 0 +
    positiveSourceDigits x 1 b 1 * B +
    positiveSourceDigits x 1 b 2 * B^2
  have hrk : (r : ℤ)^k ∣ (r : ℤ)^3 := pow_dvd_pow (r : ℤ) hk
  have ha0 : (r : ℤ)^k ∣ A 0 a - A0 := hrk.trans (sampleEntry_dvd_mod_cube x B₂ u 0 a (by decide))
  have hb0_eq : positiveSourceDigits x 0 b 0 + positiveSourceDigits x 0 b 1 * B +
      positiveSourceDigits x 0 b 2 * B^2 = A0 := by
    have hf (v : ℕ) (hv : v < 3) : positiveSourceDigits x 0 b v = positiveSourceDigits x 0 a v := by
      simp only [positiveSourceDigits, source_first_fixed x b a (hx b) (hx a) v hv]
    simp only [A0, hf 0 (by decide), hf 1 (by decide), hf 2 (by decide)]
  have hb0 : (r : ℤ)^k ∣ A 0 b - A0 := by
    rw [← hb0_eq]
    exact hrk.trans (sampleEntry_dvd_mod_cube x B₂ u 0 b (by decide))
  have ha1 : (r : ℤ)^k ∣ A 1 a - ea := hrk.trans (sampleEntry_dvd_mod_cube x B₂ u 1 a (by decide))
  have hb1 : (r : ℤ)^k ∣ A 1 b - eb := hrk.trans (sampleEntry_dvd_mod_cube x B₂ u 1 b (by decide))
  have hdiff : (r : ℤ)^k ∣ A0 * (eb - ea) - (A 0 a * A 1 b - A 0 b * A 1 a) := by
    have hid : A0 * (eb - ea) - (A 0 a * A 1 b - A 0 b * A 1 a) =
        -((A 0 a - A0) * A 1 b + A0 * (A 1 b - eb) -
          (A 0 b - A0) * A 1 a - A0 * (A 1 a - ea)) := by ring
    rw [hid]
    exact dvd_neg.mpr (dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_left ha0 _)
      (dvd_mul_of_dvd_right hb1 _)) (dvd_mul_of_dvd_left hb0 _))
      (dvd_mul_of_dvd_right ha1 _))
  have hprod : (r : ℤ)^k ∣ A0 * (eb - ea) := by
    simpa only [sub_add_cancel] using dvd_add hdiff hdvd
  have h01 : positiveSourceDigits x 0 a 0 = 1 := by
    have hval : (1 : ZMod r).val = 1 := by
      simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt (Fact.out : r.Prime).one_lt
    simp [positiveSourceDigits, source_first_one x a (hx a), hval]
  have hcop_r : IsCoprime (r : ℤ) A0 := by
    refine ⟨-(positiveSourceDigits x 0 a 1 * B₂ + positiveSourceDigits x 0 a 2 * r * B₂^2), 1, ?_⟩
    simp only [A0, h01, B]
    ring
  have hres : (r : ℤ)^k ∣ eb - ea := (hcop_r.pow_left).dvd_of_dvd_mul_left hprod
  convert hres using 1
  simp only [ea, eb, B]
  ring

/-- If `φ₀` matches and `φ₁` differs on two columns, the source-prime minor
depth is at most `1`. -/
theorem giraudin_source_minor_depth_le_one_of_phi1_ne
    {r M : ℕ} [Fact r.Prime]
    (x : Fin 3 → GaloisField r 3) (hx : ∀ c, x c ≠ 0) (B₂ : ℕ) (hB : ¬ r ∣ B₂)
    (u : Fin 3 → Fin 68 → Fin M) (a b : Fin 3) (hab : a ≠ b)
    (h0 : (Heilbronn.Encoding.galoisField3Basis r).repr
        (Heilbronn.Encoding.galoisField3Relabel r (x a)) 0 =
      (Heilbronn.Encoding.galoisField3Basis r).repr
        (Heilbronn.Encoding.galoisField3Relabel r (x b)) 0)
    (h1 : (Heilbronn.Encoding.galoisField3Basis r).repr
        (Heilbronn.Encoding.galoisField3Relabel r (x a)) 1 ≠
      (Heilbronn.Encoding.galoisField3Basis r).repr
        (Heilbronn.Encoding.galoisField3Relabel r (x b)) 1) :
    integerMatrixMinorDepth r 68
      (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) ≤ 1 := by
  by_contra hgt
  have hge : 2 ≤ integerMatrixMinorDepth r 68
      (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) := by omega
  have hall := (integerMatrixMinorDepth_tail_iff r 68 2 _ (by decide)).mpr hge
  have hdvd := minor_dvd_second_diff x hx B₂ u a b (by decide) (hall 0 1 a b (by decide) hab)
  have hd0 := positiveSourceDigits_eq_of_coord_eq x hx a b 0 h0
  rw [hd0, sub_self, zero_add] at hdvd
  have hterm2 : (r : ℤ)^2 ∣
      (positiveSourceDigits x 1 b 2 - positiveSourceDigits x 1 a 2) * ((r : ℤ) * B₂)^2 := by
    rw [mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hterm1 : (r : ℤ)^2 ∣
      (positiveSourceDigits x 1 b 1 - positiveSourceDigits x 1 a 1) * ((r : ℤ) * B₂) := by
    simpa only [add_sub_cancel_right] using dvd_sub hdvd hterm2
  have hcancel : (r : ℤ) ∣
      (positiveSourceDigits x 1 b 1 - positiveSourceDigits x 1 a 1) * (B₂ : ℤ) := by
    obtain ⟨m, hm⟩ := hterm1
    refine ⟨m, ?_⟩
    have hrne : (r : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : r.Prime).pos.ne'
    apply mul_left_cancel₀ hrne
    linarith [hm]
  have hp : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : r.Prime)
  rcases hp.dvd_or_dvd hcancel with hL | hR
  · exact not_dvd_sub_of_coord_ne x hx a b 1 h1 hL
  · exact hB (Int.natCast_dvd_natCast.mp hR)

/-- If `φ₀` and `φ₁` match and `φ₂` differs on two columns, the source-prime
minor depth is at most `2`. -/
theorem giraudin_source_minor_depth_le_two_of_phi2_ne
    {r M : ℕ} [Fact r.Prime]
    (x : Fin 3 → GaloisField r 3) (hx : ∀ c, x c ≠ 0) (B₂ : ℕ) (hB : ¬ r ∣ B₂)
    (u : Fin 3 → Fin 68 → Fin M) (a b : Fin 3) (hab : a ≠ b)
    (h0 : (Heilbronn.Encoding.galoisField3Basis r).repr
        (Heilbronn.Encoding.galoisField3Relabel r (x a)) 0 =
      (Heilbronn.Encoding.galoisField3Basis r).repr
        (Heilbronn.Encoding.galoisField3Relabel r (x b)) 0)
    (h1 : (Heilbronn.Encoding.galoisField3Basis r).repr
        (Heilbronn.Encoding.galoisField3Relabel r (x a)) 1 =
      (Heilbronn.Encoding.galoisField3Basis r).repr
        (Heilbronn.Encoding.galoisField3Relabel r (x b)) 1)
    (h2 : (Heilbronn.Encoding.galoisField3Basis r).repr
        (Heilbronn.Encoding.galoisField3Relabel r (x a)) 2 ≠
      (Heilbronn.Encoding.galoisField3Basis r).repr
        (Heilbronn.Encoding.galoisField3Relabel r (x b)) 2) :
    integerMatrixMinorDepth r 68
      (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) ≤ 2 := by
  by_contra hgt
  have hge : 3 ≤ integerMatrixMinorDepth r 68
      (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) := by omega
  have hall := (integerMatrixMinorDepth_tail_iff r 68 3 _ (by decide)).mpr hge
  have hdvd := minor_dvd_second_diff x hx B₂ u a b (by decide) (hall 0 1 a b (by decide) hab)
  have hd0 := positiveSourceDigits_eq_of_coord_eq x hx a b 0 h0
  have hd1 := positiveSourceDigits_eq_of_coord_eq x hx a b 1 h1
  rw [hd0, hd1, sub_self, sub_self, zero_mul, zero_add, zero_add] at hdvd
  have hcancel : (r : ℤ) ∣
      (positiveSourceDigits x 1 b 2 - positiveSourceDigits x 1 a 2) * (B₂ : ℤ)^2 := by
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨m, ?_⟩
    have hrne : (r : ℤ)^2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (Fact.out : r.Prime).pos.ne')
    apply mul_left_cancel₀ hrne
    rw [mul_pow] at hm
    linarith [hm]
  have hp : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : r.Prime)
  rcases hp.dvd_or_dvd hcancel with hL | hR
  · exact not_dvd_sub_of_coord_ne x hx a b 2 h2 hL
  · exact hB (Int.natCast_dvd_natCast.mp (hp.dvd_of_dvd_pow hR))

/-- Conditional moment bound when the source-prime minor depth is at most `0`. -/
theorem giraudin_actual_sampled_moment_le_two_of_phi_ne
    {r q M : ℕ} [Fact r.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField r 3) (B₂ : ℕ)
    (hM : 0 < M) (hx : ∀ a, x a ≠ 0) (hwidth : r * M < q)
    (hdiv : r ∣ M) (hB : ¬ r ∣ B₂)
    (hbase : ∑ j ∈ Finset.range 68, ((q : ℝ) / (M : ℝ)^2)^j ≤ 2)
    (a b : Fin 3) (hne : Heilbronn.Encoding.galoisField3Phi r (x a) ≠
      Heilbronn.Encoding.galoisField3Phi r (x b)) :
    (∑ u ∈ (Finset.univ : Finset (Fin 3 → Fin 68 → Fin M)),
      (1 / (M : ℝ)^204) *
        ((∑ i ∈ Finset.range 69,
          if i ≤ integerMatrixMinorDepth r 68
            (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) then
            (r : ℝ)^i else 0) *
         (∑ j ∈ Finset.range 68,
          if j ≤ integerMatrixMinorDepth q 68
            (giraudinSampleIntegerMatrix x ((r : ℤ) * q) u) then
            (q : ℝ)^j else 0))) ≤ 2 := by
  have hmoment := giraudin_sample_depth_moment_le_actual_joint_tails
    (p := r) (q := q) (M := M) (capP := 68) (capQ := 68)
    x B₂ hM (hx 0) hwidth hdiv hB 1 68 r q (by omega) (by omega)
    (by omega) (by omega)
  have hsum (u : Fin 3 → Fin 68 → Fin M) :
      (∑ i ∈ Finset.range 69,
        if i ≤ integerMatrixMinorDepth r 68
          (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) then (r : ℝ)^i else 0) = 1 := by
    rw [giraudin_source_minor_depth_eq_zero_of_phi_ne x hx B₂ u a b hne,
      Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0
      simp [hi0]
    · simp
  simp only [hsum, Finset.sum_range_one, Nat.zero_le, ite_true, pow_zero, one_mul,
    Nat.zero_sub, Nat.mul_zero, mul_one] at hmoment ⊢
  refine hmoment.trans (le_trans (le_of_eq ?_) hbase)
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  rw [pow_mul, ← mul_pow]
  congr 1
  rw [div_pow, one_pow]
  ring

#print axioms Heilbronn.Giraudin.giraudin_actual_sampled_moment_le_two_of_phi_ne

/-- Conditional moment bound when the source-prime minor depth is at most `1`. -/
private theorem moment_le_of_depth_le_one
    {r q M : ℕ} [Fact r.Prime] [Fact q.Prime]
    (x : Fin 3 → GaloisField r 3) (B₂ : ℕ)
    (hM : 0 < M) (hx : ∀ a, x a ≠ 0) (hwidth : r * M < q)
    (hdiv : r ∣ M) (hB : ¬ r ∣ B₂)
    (hbase : ∑ j ∈ Finset.range 68, ((q : ℝ) / (M : ℝ)^2)^j ≤ 2)
    (hd : ∀ u : Fin 3 → Fin 68 → Fin M,
      integerMatrixMinorDepth r 68 (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) ≤ 1) :
    (∑ u ∈ (Finset.univ : Finset (Fin 3 → Fin 68 → Fin M)),
      (1 / (M : ℝ)^204) *
        ((∑ i ∈ Finset.range 69,
          if i ≤ integerMatrixMinorDepth r 68
            (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) then
            (r : ℝ)^i else 0) *
         (∑ j ∈ Finset.range 68,
          if j ≤ integerMatrixMinorDepth q 68
            (giraudinSampleIntegerMatrix x ((r : ℤ) * q) u) then
            (q : ℝ)^j else 0))) ≤ 2 + 2 * (r : ℝ) := by
  have hmoment := giraudin_sample_depth_moment_le_actual_joint_tails
    (p := r) (q := q) (M := M) (capP := 68) (capQ := 68)
    x B₂ hM (hx 0) hwidth hdiv hB 2 68 r q (by omega) (by omega)
    (by omega) (by omega)
  have hsum (u : Fin 3 → Fin 68 → Fin M) :
      (∑ i ∈ Finset.range 69,
        if i ≤ integerMatrixMinorDepth r 68
          (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) then (r : ℝ)^i else 0) =
      ∑ i ∈ Finset.range 2,
        if i ≤ integerMatrixMinorDepth r 68
          (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) then (r : ℝ)^i else 0 := by
    apply (Finset.sum_subset (Finset.range_mono (by decide : 2 ≤ 69)) ?_).symm
    intro i _ hi
    have hge : 2 ≤ i := by simpa [Finset.mem_range] using hi
    have := hd u
    simp [show ¬ i ≤ integerMatrixMinorDepth r 68
      (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) by omega]
  simp_rw [hsum]
  have hsum_eq := actual_joint_tail_rewrite (r := r) (q := q) (M := M) (NP := 2) hM
    (Fact.out : r.Prime).pos
  refine hmoment.trans (hsum_eq.le.trans ?_)
  calc
    (∑ j ∈ Finset.range 68, ∑ i ∈ Finset.range 2,
        (r : ℝ)^i * ((q : ℝ) / (M : ℝ)^2)^j * (1 / (r : ℝ))^(2 * (i - j - 1)))
        = (1 + (r : ℝ)) * ∑ j ∈ Finset.range 68, ((q : ℝ) / (M : ℝ)^2)^j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp [Finset.sum_range_succ, pow_zero, pow_one]
      ring
    _ ≤ (1 + (r : ℝ)) * 2 := mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = 2 + 2 * (r : ℝ) := by ring

/-- Conditional moment bound when the source-prime minor depth is at most `2`
and `q / M^2 ≤ 1 / 6`. -/
private theorem moment_le_of_depth_le_two
    {r q M : ℕ} [Fact r.Prime] [Fact q.Prime] (hr : 5 ≤ r)
    (x : Fin 3 → GaloisField r 3) (B₂ : ℕ)
    (hM : 0 < M) (hx : ∀ a, x a ≠ 0) (hwidth : r * M < q)
    (hdiv : r ∣ M) (hB : ¬ r ∣ B₂)
    (hratio : (q : ℝ) / (M : ℝ)^2 ≤ 1 / 6)
    (hbase : ∑ j ∈ Finset.range 68, ((q : ℝ) / (M : ℝ)^2)^j ≤ 2)
    (hd : ∀ u : Fin 3 → Fin 68 → Fin M,
      integerMatrixMinorDepth r 68 (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) ≤ 2) :
    (∑ u ∈ (Finset.univ : Finset (Fin 3 → Fin 68 → Fin M)),
      (1 / (M : ℝ)^204) *
        ((∑ i ∈ Finset.range 69,
          if i ≤ integerMatrixMinorDepth r 68
            (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) then
            (r : ℝ)^i else 0) *
         (∑ j ∈ Finset.range 68,
          if j ≤ integerMatrixMinorDepth q 68
            (giraudinSampleIntegerMatrix x ((r : ℤ) * q) u) then
            (q : ℝ)^j else 0))) ≤ 3 * (r : ℝ)^2 := by
  have hmoment := giraudin_sample_depth_moment_le_actual_joint_tails
    (p := r) (q := q) (M := M) (capP := 68) (capQ := 68)
    x B₂ hM (hx 0) hwidth hdiv hB 3 68 r q (by omega) (by omega)
    (by omega) (by omega)
  have hsum (u : Fin 3 → Fin 68 → Fin M) :
      (∑ i ∈ Finset.range 69,
        if i ≤ integerMatrixMinorDepth r 68
          (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) then (r : ℝ)^i else 0) =
      ∑ i ∈ Finset.range 3,
        if i ≤ integerMatrixMinorDepth r 68
          (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) then (r : ℝ)^i else 0 := by
    apply (Finset.sum_subset (Finset.range_mono (by decide : 3 ≤ 69)) ?_).symm
    intro i _ hi
    have hge : 3 ≤ i := by simpa [Finset.mem_range] using hi
    have := hd u
    simp [show ¬ i ≤ integerMatrixMinorDepth r 68
      (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) by omega]
  simp_rw [hsum]
  have hsum_eq := actual_joint_tail_rewrite (r := r) (q := q) (M := M) (NP := 3) hM
    (Fact.out : r.Prime).pos
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr5 : (5 : ℝ) ≤ r := by exact_mod_cast hr
  have htail_j : ∑ s ∈ Finset.range 67, ((q : ℝ) / (M : ℝ)^2)^(s + 1) ≤ 1 / 3 := by
    have hsub : ∑ s ∈ Finset.range 67, ((q : ℝ) / (M : ℝ)^2)^s ≤
        ∑ j ∈ Finset.range 68, ((q : ℝ) / (M : ℝ)^2)^j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by decide))
        (fun _ _ _ => by positivity)
    calc
      ∑ s ∈ Finset.range 67, ((q : ℝ) / (M : ℝ)^2)^(s + 1)
          = ((q : ℝ) / (M : ℝ)^2) * ∑ s ∈ Finset.range 67, ((q : ℝ) / (M : ℝ)^2)^s := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; rw [pow_succ]; ring
      _ ≤ (1 / 6) * 2 := mul_le_mul hratio (hsub.trans hbase) (by positivity) (by norm_num)
      _ = 1 / 3 := by norm_num
  refine hmoment.trans (hsum_eq.le.trans ?_)
  rw [show (68 : ℕ) = 1 + 67 by decide, Finset.sum_range_add]
  have h0 : (∑ j ∈ Finset.range 1, ∑ i ∈ Finset.range 3,
      (r : ℝ)^i * ((q : ℝ) / (M : ℝ)^2)^j * (1 / (r : ℝ))^(2 * (i - j - 1))) = 2 + (r : ℝ) := by
    simp [Finset.sum_range_succ, pow_zero, pow_one]
    field_simp
    ring
  have hrest : (∑ s ∈ Finset.range 67, ∑ i ∈ Finset.range 3,
      (r : ℝ)^i * ((q : ℝ) / (M : ℝ)^2)^(1 + s) * (1 / (r : ℝ))^(2 * (i - (1 + s) - 1))) ≤
      (r : ℝ)^2 := by
    calc
      _ = (1 + (r : ℝ) + (r : ℝ)^2) * ∑ s ∈ Finset.range 67, ((q : ℝ) / (M : ℝ)^2)^(s + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        have hs0 : (0 : ℕ) - (1 + s) - 1 = 0 := by omega
        have hs1 : (1 : ℕ) - (1 + s) - 1 = 0 := by omega
        have hs2 : (2 : ℕ) - (1 + s) - 1 = 0 := by omega
        rw [show 1 + s = s + 1 by omega]
        simp [Finset.sum_range_succ, hs0, hs1, hs2, pow_zero, pow_one, add_comm]
        ring
      _ ≤ (1 + (r : ℝ) + (r : ℝ)^2) * (1 / 3) :=
        mul_le_mul_of_nonneg_left htail_j (by positivity)
      _ ≤ (r : ℝ)^2 := by nlinarith
  rw [h0]
  nlinarith

/-- Uniform digit expectation of the truncated divisor-sum majorant on the
short determinant residue event, for three fixed nonzero labels. -/
noncomputable def giraudinShortDetMoment {r q M : ℕ} [Fact r.Prime] [Fact q.Prime]
    (B₂ : ℕ) (x : Fin 3 → GaloisField r 3) : ℝ := by
  classical
  exact ∑ u : Fin 3 → Fin 68 → Fin M,
    if giraudinShortDetEvent B₂ x u then
      (1 / (M : ℝ)^204) *
        ((∑ i ∈ Finset.range 69,
          if i ≤ integerMatrixMinorDepth r 68
            (giraudinSampleIntegerMatrix x ((r : ℤ) * B₂) u) then (r : ℝ)^i else 0) *
         (∑ j ∈ Finset.range 68,
          if j ≤ integerMatrixMinorDepth q 68
            (giraudinSampleIntegerMatrix x ((r : ℤ) * q) u) then (q : ℝ)^j else 0))
    else 0

set_option maxRecDepth 5000 in
/-- Tuned Corollary 3.4 using three-coordinate `φ` stratification.
Retains the exact `33 / r^3` budget for all primes `r ≥ 5` even under
the growing `r * q / M^2 ≍ r^(2/67)` ratio. -/
theorem giraudin_short_det_divisor_moment_le {r q M : ℕ} [Fact r.Prime] [Fact q.Prime]
    (hr : 5 ≤ r) (hM : 0 < M) (hwidth : r * M < q)
    (hQ : 600 * (68 : ℤ)^2 * (r : ℤ)^2 * M < (q : ℤ))
    (hdiv : r ∣ M) (hB : ¬ r ∣ q)
    (hratio : (q : ℝ) / (M : ℝ)^2 ≤ 1 / 6)
    (hbase : ∑ j ∈ Finset.range 68, ((q : ℝ) / (M : ℝ)^2)^j ≤ 2)
    (hgrowth : ∑ j ∈ Finset.range 68, (((r : ℝ) * q) / (M : ℝ)^2)^j ≤
      68 + (r : ℝ)^2 / 4^63) :
    (∑ a : NonzeroGaloisField3 r, ∑ b : NonzeroGaloisField3 r,
      ∑ c : NonzeroGaloisField3 r,
        giraudinShortDetMoment (q := q) (M := M) q
          ![(a : GaloisField r 3), (b : GaloisField r 3), (c : GaloisField r 3)]) /
      (Fintype.card (NonzeroGaloisField3 r) : ℝ)^3 ≤ 33 / (r : ℝ)^3 := by
  classical
  let Λ := NonzeroGaloisField3 r
  let φ0 : Λ → ZMod r := fun a => relabelCoord r 0 a
  let φ1 : Λ → ZMod r := fun a => relabelCoord r 1 a
  let φ2 : Λ → ZMod r := fun a => relabelCoord r 2 a
  let x (a b c : Λ) : Fin 3 → GaloisField r 3 := ![a.1, b.1, c.1]
  let f (a b c : Λ) := giraudinShortDetMoment (q := q) (M := M) q (x a b c)
  have hx (a b c : Λ) (j : Fin 3) : x a b c j ≠ 0 := by
    fin_cases j
    · exact a.2
    · exact b.2
    · exact c.2
  have hzero (a b c : Λ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      f a b c = 0 := by
    unfold f giraudinShortDetMoment
    apply Finset.sum_eq_zero
    intro u _
    have hn : ¬ giraudinShortDetEvent q (x a b c) (M := M) u := by
      intro he
      rcases giraudin_short_det_event_repeated_labels hr q hQ (x a b c) u he with h | h | h
      · exact hab (Subtype.ext h)
      · exact hac (Subtype.ext h)
      · exact hbc (Subtype.ext h)
    simp only [ite_eq_right hn]
  have hdrop (a b c : Λ) : f a b c ≤
      ∑ u : Fin 3 → Fin 68 → Fin M, (1 / (M : ℝ)^204) *
        ((∑ i ∈ Finset.range 69,
          if i ≤ integerMatrixMinorDepth r 68
            (giraudinSampleIntegerMatrix (x a b c) ((r : ℤ) * q) u) then (r : ℝ)^i else 0) *
         (∑ j ∈ Finset.range 68,
          if j ≤ integerMatrixMinorDepth q 68
            (giraudinSampleIntegerMatrix (x a b c) ((r : ℤ) * q) u) then (q : ℝ)^j else 0)) := by
    unfold f giraudinShortDetMoment
    apply Finset.sum_le_sum
    intro u _
    split_ifs
    · rfl
    · apply mul_nonneg (by positivity)
      apply mul_nonneg <;> apply Finset.sum_nonneg <;> intro _ _ <;> split_ifs <;> positivity
  let W3 : ℝ := 2 + 3 * (r : ℝ) * (68 + (r : ℝ)^2 / 4^63)
  let g2 (a c : Λ) : ℝ :=
    2 + (if φ0 a = φ0 c then 2 * (r : ℝ) else 0) +
      (if φ0 a = φ0 c ∧ φ1 a = φ1 c then 3 * (r : ℝ)^2 else 0)
  have hg2_nonneg (a c : Λ) : 0 ≤ g2 a c := by
    dsimp [g2]; split_ifs <;> positivity
  have hW3_nonneg : 0 ≤ W3 := by dsimp [W3]; positivity
  have hbound_all (a b c : Λ) : f a b c ≤ W3 :=
    (hdrop a b c).trans (giraudin_actual_sampled_moment_le_of_growth
      (x a b c) q hM (hx a b c 0) hwidth hdiv hB hbase hgrowth)
  have hbound_pair (a b c : Λ) (i j : Fin 3) (hij : i ≠ j)
      (hxi : x a b c i = a.1) (hxj : x a b c j = c.1) (hne : a ≠ c) :
      f a b c ≤ g2 a c := by
    apply (hdrop a b c).trans
    by_cases h0 : φ0 a = φ0 c
    · by_cases h1 : φ1 a = φ1 c
      · have h2 : φ2 a ≠ φ2 c := by
          intro h2eq
          apply hne
          apply Subtype.ext
          apply Heilbronn.Encoding.galoisField3Relabel_injective r
          apply (Heilbronn.Encoding.galoisField3Basis r).repr.injective
          ext v
          fin_cases v
          · exact h0
          · exact h1
          · exact h2eq
        have hd (u : Fin 3 → Fin 68 → Fin M) :
            integerMatrixMinorDepth r 68
              (giraudinSampleIntegerMatrix (x a b c) ((r : ℤ) * q) u) ≤ 2 :=
          giraudin_source_minor_depth_le_two_of_phi2_ne (x a b c) (hx a b c) q hB u i j hij
            (by simpa [φ0, relabelCoord, hxi, hxj] using h0)
            (by simpa [φ1, relabelCoord, hxi, hxj] using h1)
            (by simpa [φ2, relabelCoord, hxi, hxj] using h2)
        have hm := moment_le_of_depth_le_two hr (x a b c) q hM (hx a b c) hwidth hdiv hB
          hratio hbase hd
        exact hm.trans (by dsimp [g2]; simp [h0, h1]; positivity)
      · have hd (u : Fin 3 → Fin 68 → Fin M) :
            integerMatrixMinorDepth r 68
              (giraudinSampleIntegerMatrix (x a b c) ((r : ℤ) * q) u) ≤ 1 :=
          giraudin_source_minor_depth_le_one_of_phi1_ne (x a b c) (hx a b c) q hB u i j hij
            (by simpa [φ0, relabelCoord, hxi, hxj] using h0)
            (by simpa [φ1, relabelCoord, hxi, hxj] using h1)
        have hm := moment_le_of_depth_le_one (x a b c) q hM (hx a b c) hwidth hdiv hB hbase hd
        exact hm.trans (by dsimp [g2]; simp [h0, h1])
    · have hm := giraudin_actual_sampled_moment_le_two_of_phi_ne
        (x a b c) q hM (hx a b c) hwidth hdiv hB hbase i j
        (by simpa [φ0, relabelCoord, Heilbronn.Encoding.galoisField3Phi, hxi, hxj] using h0)
      exact hm.trans (by dsimp [g2]; simp [h0])
  have hpt (a b c : Λ) : f a b c ≤
      (if a = b ∧ a = c then W3 else 0) +
      (if a = b ∧ a ≠ c then g2 a c else 0) +
      (if a = c ∧ a ≠ b then g2 a b else 0) +
      (if b = c ∧ a ≠ b then g2 b a else 0) := by
    by_cases hab : a = b
    · by_cases hac : a = c
      · simp [hab, hac, hbound_all a b c]
      · have h := hbound_pair a b c 0 2 (by decide) rfl rfl hac
        simp [hab, hac, h]
    · by_cases hac : a = c
      · have h' := hbound_pair a b c 0 1 (by decide) rfl rfl hab
        simp [hab, hac, h']
      · by_cases hbc : b = c
        · have hba : f a b c ≤ g2 b a := by
            apply (hdrop a b c).trans
            by_cases h0 : φ0 b = φ0 a
            · by_cases h1 : φ1 b = φ1 a
              · have h2 : φ2 b ≠ φ2 a := by
                  intro h2eq
                  apply hab
                  apply Subtype.ext
                  apply Heilbronn.Encoding.galoisField3Relabel_injective r
                  apply (Heilbronn.Encoding.galoisField3Basis r).repr.injective
                  ext v; fin_cases v
                  · exact h0.symm
                  · exact h1.symm
                  · exact h2eq.symm
                have hd (u : Fin 3 → Fin 68 → Fin M) :
                    integerMatrixMinorDepth r 68
                      (giraudinSampleIntegerMatrix (x a b c) ((r : ℤ) * q) u) ≤ 2 :=
                  giraudin_source_minor_depth_le_two_of_phi2_ne (x a b c) (hx a b c) q hB u 1 0
                    (by decide)
                    (by simpa [φ0, relabelCoord, x] using h0)
                    (by simpa [φ1, relabelCoord, x] using h1)
                    (by simpa [φ2, relabelCoord, x] using h2)
                exact (moment_le_of_depth_le_two hr (x a b c) q hM (hx a b c) hwidth hdiv hB
                  hratio hbase hd).trans (by dsimp [g2]; simp [h0, h1]; positivity)
              · have hd (u : Fin 3 → Fin 68 → Fin M) :
                    integerMatrixMinorDepth r 68
                      (giraudinSampleIntegerMatrix (x a b c) ((r : ℤ) * q) u) ≤ 1 :=
                  giraudin_source_minor_depth_le_one_of_phi1_ne (x a b c) (hx a b c) q hB u 1 0
                    (by decide)
                    (by simpa [φ0, relabelCoord, x] using h0)
                    (by simpa [φ1, relabelCoord, x] using h1)
                exact (moment_le_of_depth_le_one (x a b c) q hM (hx a b c) hwidth hdiv hB
                  hbase hd).trans (by dsimp [g2]; simp [h0, h1])
            · exact (giraudin_actual_sampled_moment_le_two_of_phi_ne
                (x a b c) q hM (hx a b c) hwidth hdiv hB hbase 1 0
                (by simpa [φ0, relabelCoord, Heilbronn.Encoding.galoisField3Phi, x] using h0)).trans
                (by dsimp [g2]; simp [h0])
          simp [hab, hac, hbc, hba]
        · simp [hab, hac, hbc, hzero a b c hab hac hbc]
  have hfib0 (a : Λ) : Fintype.card {b : Λ // φ0 a = φ0 b} ≤ r^2 := by
    let e : {b : Λ // φ0 a = φ0 b} ≃ NonzeroPhiFiber r (φ0 a) :=
      Equiv.subtypeEquiv (Equiv.refl _) (fun b => eq_comm)
    rw [Fintype.card_congr e]
    exact nonzero_galoisField3_phi_fiber_card_le r (φ0 a)
  have hfib01 (a : Λ) : Fintype.card {b : Λ // φ0 a = φ0 b ∧ φ1 a = φ1 b} ≤ r := by
    let j : {b : Λ // φ0 a = φ0 b ∧ φ1 a = φ1 b} → ZMod r := fun b => φ2 b.1
    have hj : Function.Injective j := by
      intro b c hbc
      apply Subtype.ext
      apply Subtype.ext
      apply Heilbronn.Encoding.galoisField3Relabel_injective r
      apply (Heilbronn.Encoding.galoisField3Basis r).repr.injective
      ext v; fin_cases v
      · exact b.2.1.symm.trans c.2.1
      · exact b.2.2.symm.trans c.2.2
      · exact hbc
    simpa only [ZMod.card] using Fintype.card_le_of_injective j hj
  let n : ℝ := Fintype.card Λ
  have hg2_sum : (∑ a : Λ, ∑ c : Λ, g2 a c) ≤ n * (2 * n + 2 * (r : ℝ)^3 + 3 * (r : ℝ)^3) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    simp only [g2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h0c : (∑ c : Λ, if φ0 a = φ0 c then (2 * (r : ℝ)) else 0) ≤ 2 * (r : ℝ)^3 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.filter (fun c : Λ => φ0 a = φ0 c)).card : ℝ) ≤ (r : ℝ)^2 := by
        exact_mod_cast (by simpa only [Fintype.card_subtype] using hfib0 a)
      calc _ ≤ (r : ℝ)^2 * (2 * (r : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 * (r : ℝ)^3 := by ring
    have h01c : (∑ c : Λ, if φ0 a = φ0 c ∧ φ1 a = φ1 c then (3 * (r : ℝ)^2) else 0) ≤
        3 * (r : ℝ)^3 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.filter (fun c : Λ => φ0 a = φ0 c ∧ φ1 a = φ1 c)).card : ℝ) ≤ r := by
        exact_mod_cast (by simpa only [Fintype.card_subtype] using hfib01 a)
      calc _ ≤ (r : ℝ) * (3 * (r : ℝ)^2) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 3 * (r : ℝ)^3 := by ring
    have hn_eq : (Fintype.card Λ : ℝ) = n := rfl
    linarith [h0c, h01c, hn_eq]
  have hsum_le : (∑ a : Λ, ∑ b : Λ, ∑ c : Λ, f a b c) ≤
      n * W3 + 3 * (∑ a : Λ, ∑ c : Λ, g2 a c) := by
    calc
      _ ≤ ∑ a : Λ, ∑ b : Λ, ∑ c : Λ,
          ((if a = b ∧ a = c then W3 else 0) +
           (if a = b ∧ a ≠ c then g2 a c else 0) +
           (if a = c ∧ a ≠ b then g2 a b else 0) +
           (if b = c ∧ a ≠ b then g2 b a else 0)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          Finset.sum_le_sum fun c _ => hpt a b c
      _ ≤ ∑ a : Λ, ∑ b : Λ, ∑ c : Λ,
          ((if a = b ∧ a = c then W3 else 0) +
           (if a = b then g2 a c else 0) +
           (if a = c then g2 a b else 0) +
           (if b = c then g2 b a else 0)) := by
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro b _
        apply Finset.sum_le_sum; intro c _
        have h1 : (if a = b ∧ a ≠ c then g2 a c else 0) ≤ if a = b then g2 a c else 0 := by
          by_cases h : a = b <;> simp [h, hg2_nonneg]
          split_ifs <;> linarith [hg2_nonneg a c]
        have h2 : (if a = c ∧ a ≠ b then g2 a b else 0) ≤ if a = c then g2 a b else 0 := by
          by_cases h : a = c <;> simp [h, hg2_nonneg]
          split_ifs <;> linarith [hg2_nonneg a b]
        have h3 : (if b = c ∧ a ≠ b then g2 b a else 0) ≤ if b = c then g2 b a else 0 := by
          by_cases h : b = c <;> simp [h, hg2_nonneg]
          split_ifs <;> linarith [hg2_nonneg b a]
        linarith
      _ = n * W3 + 3 * (∑ a : Λ, ∑ c : Λ, g2 a c) := by
        simp only [Finset.sum_add_distrib]
        have hs0 : (∑ a : Λ, ∑ b : Λ, ∑ c : Λ, if a = b ∧ a = c then W3 else 0) = n * W3 := by
          simp [n, ite_and]
        have hs1 : (∑ a : Λ, ∑ b : Λ, ∑ c : Λ, if a = b then g2 a c else 0) =
            ∑ a : Λ, ∑ c : Λ, g2 a c := by simp
        have hs2 : (∑ a : Λ, ∑ b : Λ, ∑ c : Λ, if a = c then g2 a b else 0) =
            ∑ a : Λ, ∑ b : Λ, g2 a b := by simp
        have hs3 : (∑ a : Λ, ∑ b : Λ, ∑ c : Λ, if b = c then g2 b a else 0) =
            ∑ a : Λ, ∑ b : Λ, g2 a b := by
          simp
          exact Finset.sum_comm
        rw [hs0, hs1, hs2, hs3]; ring
  have hnpos : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hn_val : n = (r : ℝ)^3 - 1 := by
    dsimp [n]
    rw [nonzero_galoisField3_card, Nat.cast_sub (Nat.one_le_pow 3 r (by omega))]
    push_cast; rfl
  have hrR : (5 : ℝ) ≤ r := by exact_mod_cast hr
  have hW3_le : W3 ≤ 2 + 204 * (r : ℝ) + (r : ℝ)^3 := by
    dsimp [W3]
    have h4 : (3 : ℝ) * (1 / 4^63) ≤ 1 := by norm_num
    nlinarith [mul_le_mul_of_nonneg_right h4 (pow_nonneg (by positivity : (0 : ℝ) ≤ r) 3)]
  apply (div_le_iff₀ (pow_pos hnpos 3)).mpr
  calc
    (∑ a : Λ, ∑ b : Λ, ∑ c : Λ, f a b c)
        ≤ n * W3 + 3 * (n * (2 * n + 2 * (r : ℝ)^3 + 3 * (r : ℝ)^3)) := by
          nlinarith [hsum_le, hg2_sum]
    _ = n * (W3 + 6 * n + 15 * (r : ℝ)^3) := by ring
    _ ≤ n * ((2 + 204 * (r : ℝ) + (r : ℝ)^3) + 6 * n + 15 * (r : ℝ)^3) :=
        mul_le_mul_of_nonneg_left (by linarith [hW3_le]) hnpos.le
    _ ≤ 33 / (r : ℝ)^3 * n^3 := by
      have hrpos : (0 : ℝ) < r := by positivity
      have hpoly : (r : ℝ)^3 * (6 * n + 16 * (r : ℝ)^3 + 204 * (r : ℝ) + 2) ≤ 33 * n^2 := by
        rw [hn_val]
        have ht : 0 ≤ (r : ℝ) - 5 := sub_nonneg.mpr hrR
        have hdiff : 33 * ((r : ℝ)^3 - 1)^2 -
            (r : ℝ)^3 * (6 * ((r : ℝ)^3 - 1) + 16 * (r : ℝ)^3 + 204 * (r : ℝ) + 2) =
            36658 + 99600 * ((r : ℝ) - 5) + 71595 * ((r : ℝ) - 5)^2 +
              23358 * ((r : ℝ) - 5)^3 + 3921 * ((r : ℝ) - 5)^4 +
              330 * ((r : ℝ) - 5)^5 + 11 * ((r : ℝ) - 5)^6 := by ring
        have hpos : 0 ≤ 36658 + 99600 * ((r : ℝ) - 5) + 71595 * ((r : ℝ) - 5)^2 +
              23358 * ((r : ℝ) - 5)^3 + 3921 * ((r : ℝ) - 5)^4 +
              330 * ((r : ℝ) - 5)^5 + 11 * ((r : ℝ) - 5)^6 := by positivity
        linarith
      have hscaled := mul_le_mul_of_nonneg_left hpoly hnpos.le
      rw [show 33 / (r : ℝ)^3 * n^3 = n * (33 * n^2) / (r : ℝ)^3 by ring]
      apply (le_div_iff₀ (pow_pos hrpos 3)).mpr
      nlinarith [hscaled]

#print axioms Heilbronn.Giraudin.giraudin_short_det_divisor_moment_le

/-- The weighted short determinant estimate at the tuned digit width
`M ≍ r^(199/67)` (`δ = 2/67`) and Bertrand interval for the base prime. -/
theorem giraudin_actual_short_det_divisor_moment_le {r q : ℕ}
    [Fact r.Prime] [Fact q.Prime] (hr : 5 ≤ r)
    (hlo : giraudinPrimeSearchBound r < q) (hhi : q ≤ 2 * giraudinPrimeSearchBound r) :
    (∑ a : NonzeroGaloisField3 r, ∑ b : NonzeroGaloisField3 r,
      ∑ c : NonzeroGaloisField3 r,
        giraudinShortDetMoment (q := q) (M := giraudinRowWidth r) q
          ![(a : GaloisField r 3), (b : GaloisField r 3), (c : GaloisField r 3)]) /
      (Fintype.card (NonzeroGaloisField3 r) : ℝ)^3 ≤ 33 / (r : ℝ)^3 := by
  have hrpos : 0 < r := (Fact.out : Nat.Prime r).pos
  have hM : 0 < giraudinRowWidth r := giraudinRowWidth_pos hrpos
  have hwidth : r * giraudinRowWidth r < q := by
    have hfactor : r ≤ 600 * 68^2 * r^2 := by
      calc
        r ≤ r^2 := by exact Nat.le_self_pow (by decide) r
        _ ≤ _ := by omega
    exact (Nat.mul_le_mul_right _ hfactor).trans_lt hlo
  have hQ : 600 * (68 : ℤ)^2 * (r : ℤ)^2 * giraudinRowWidth r < (q : ℤ) := by
    exact_mod_cast (show 600 * 68^2 * r^2 * giraudinRowWidth r < q from hlo)
  have hdiv : r ∣ giraudinRowWidth r := by
    unfold giraudinRowWidth
    exact dvd_mul_of_dvd_right (dvd_mul_right r _) _
  have hB : ¬ r ∣ q := by
    intro hd
    have hrq : r < q := (by simpa using Nat.mul_le_mul_left r hM : r ≤ r * giraudinRowWidth r).trans_lt hwidth
    exact ((Nat.dvd_prime (Fact.out : Nat.Prime q)).1 hd).elim (by omega) (by omega)
  have hratio : (q : ℝ) / (giraudinRowWidth r : ℝ)^2 ≤ 1 / 6 := by
    have hparam := (giraudin_parameter_bounds r q hrpos hlo hhi).2
    have h3 : 3 * r ≤ 2 * giraudinRoot r := by
      have hpow : (3 * r)^67 ≤ (2 * giraudinRoot r)^67 := calc
        (3 * r)^67 = 3^67 * r^67 := by ring
        _ ≤ (2^67 * 5^65) * r^67 := Nat.mul_le_mul_right _ (by norm_num)
        _ ≤ (2^67 * r^65) * r^67 := Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 65))
        _ = 2^67 * r^132 := by ring
        _ ≤ 2^67 * giraudinRoot r ^ 67 := Nat.mul_le_mul_left _ (giraudinRoot_pow_ge r)
        _ = (2 * giraudinRoot r)^67 := by ring
      by_contra hlt
      have : (2 * giraudinRoot r)^67 < (3 * r)^67 := Nat.pow_lt_pow_left (by omega) (by decide)
      exact (not_lt_of_ge hpow) this
    have hnat : 6 * q * giraudinRoot r ≤ giraudinRoot r * giraudinRowWidth r ^ 2 := calc
      6 * q * giraudinRoot r = (2 * (6 * q * giraudinRoot r)) / 2 := by
        rw [Nat.mul_div_right _ (by decide)]
      _ = (3 * (4 * q * giraudinRoot r)) / 2 := by ring_nf
      _ ≤ (3 * (r * giraudinRowWidth r ^ 2)) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul_left 3 (by exact_mod_cast hparam))
      _ = ((3 * r) * giraudinRowWidth r ^ 2) / 2 := by ring_nf
      _ ≤ ((2 * giraudinRoot r) * giraudinRowWidth r ^ 2) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul_right _ h3)
      _ = giraudinRoot r * giraudinRowWidth r ^ 2 := by
        rw [show (2 * giraudinRoot r) * giraudinRowWidth r ^ 2 =
          2 * (giraudinRoot r * giraudinRowWidth r ^ 2) by ring, Nat.mul_div_right _ (by decide)]
    have hnat' : 6 * q ≤ giraudinRowWidth r ^ 2 :=
      Nat.le_of_mul_le_mul_left (by simpa [mul_comm, mul_left_comm, mul_assoc] using hnat)
        (giraudinRoot_pos hrpos)
    have hMpos : (0 : ℝ) < giraudinRowWidth r := by exact_mod_cast hM
    rw [div_le_div_iff₀ (sq_pos_of_pos hMpos) (by norm_num)]
    exact_mod_cast (show q * 6 ≤ giraudinRowWidth r ^ 2 by linarith)
  exact giraudin_short_det_divisor_moment_le hr hM hwidth hQ hdiv hB
    hratio
    (giraudin_b_geometric_sum r q 68 hrpos hlo hhi)
    (giraudin_theta_growth_sum r q hrpos hlo hhi)

#print axioms Heilbronn.Giraudin.giraudin_actual_short_det_divisor_moment_le

end Heilbronn.Giraudin
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

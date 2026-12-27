/- Copyright (c) 2026 Alex "pumpkinhe4d" Lipkinz with OpenAI Codex. Apache-2.0. -/
import Submission.GiraudinTripleCount

/-! A projective fibre meets at most two residues of a cap. Each such residue
leaves exactly L possible CRT heights before constraints on the other coordinates. -/

namespace Heilbronn.Giraudin

noncomputable section

open OAI.Problem355 IntegerSampling

attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

private lemma ray_height_ne_zero {N : ℕ} (hN : 0 < N) (x : SampleBox N) :
    (x 2).val ≠ 0 := by
  have hx := (box_bounds x).2.2.2.2.1
  omega

private lemma ray_cross_height {N : ℕ} (hN : 0 < N) (x y : SampleBox N)
    (hp : project x = project y) (i : Fin 3) :
    (x i).val * (y 2).val = (y i).val * (x 2).val := by
  have hx : ((x 2).val : ℝ) ≠ 0 := by exact_mod_cast ray_height_ne_zero hN x
  have hy : ((y 2).val : ℝ) ≠ 0 := by exact_mod_cast ray_height_ne_zero hN y
  change (((x 0).val : ℝ) / (x 2).val, ((x 1).val : ℝ) / (x 2).val) =
    (((y 0).val : ℝ) / (y 2).val, ((y 1).val : ℝ) / (y 2).val) at hp
  simp only [Prod.mk.injEq, div_eq_div_iff hx hy] at hp
  obtain ⟨h0, h1⟩ := hp
  norm_cast at h0 h1
  fin_cases i
  · change (x 0).val * (y 2).val = (y 0).val * (x 2).val
    nlinarith only [h0]
  · change (x 1).val * (y 2).val = (y 1).val * (x 2).val
    nlinarith only [h1]
  · exact mul_comm _ _

/-- Cancel the height over the integers. It need not be a unit modulo q. -/
private lemma ray_cross {N q : ℕ} (hN : 0 < N) (x y : SampleBox N)
    (hp : project x = project y) (i j : Fin 3) :
    residue q x i * residue q y j = residue q y i * residue q x j := by
  have h : (x i).val * (y j).val = (y i).val * (x j).val := by
    apply mul_left_cancel₀ (ray_height_ne_zero hN x)
    calc
      _ = (x i).val * ((y j).val * (x 2).val) := by ring
      _ = (x i).val * ((x j).val * (y 2).val) := by
        rw [← ray_cross_height hN x y hp j]
      _ = ((x i).val * (y 2).val) * (x j).val := by ring
      _ = ((y i).val * (x 2).val) * (x j).val := by
        rw [ray_cross_height hN x y hp i]
      _ = _ := by ring
  simpa only [residue, Int.cast_mul] using congrArg (fun z : ℤ => (z : ZMod q)) h

/-- A common projective point forces all minors to vanish already
before the shared transformation. Work in the main residue ring,
where neither projection height need be a unit. -/
theorem ray_main_minor {N h : ℕ} (hN : 0 < N) (x y : SampleBox N)
    (hp : project x = project y) (G : OrbitSampling.MainGroup h)
    (u v : Fin 3 → ZMod h) (hx : residue h x = G • u) (hy : residue h y = G • v)
    (i j : Fin 3) : u i * v j = v i * u j := by
  have hlin (a b : Fin 3 → ZMod h) :
      (∑ k, a k * residue h x k) * (∑ l, b l * residue h y l) =
      (∑ k, a k * residue h y k) * (∑ l, b l * residue h x l) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    calc
      _ = a k * b l * (residue h x k * residue h y l) := by ring
      _ = a k * b l * (residue h y k * residue h x l) := by
        rw [ray_cross (q := h) hN x y hp k l]
      _ = _ := by ring
  have hm : (G⁻¹ • residue h x) i * (G⁻¹ • residue h y) j =
      (G⁻¹ • residue h y) i * (G⁻¹ • residue h x) j :=
    hlin ((G⁻¹).val i) ((G⁻¹).val j)
  simpa only [hx, hy, inv_smul_smul] using hm

#print axioms ray_main_minor


private lemma ray_residue_multiple {N q : ℕ} [Fact q.Prime] (hN : 0 < N)
    (x y : SampleBox N) (hp : project x = project y) (hx : residue q x ≠ 0) :
    ∃ c : ZMod q, residue q y = c • residue q x := by
  have hex : ∃ i, residue q x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hex
  refine ⟨residue q y i / residue q x i, ?_⟩
  funext j
  change residue q y j = residue q y i / residue q x i * residue q x j
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hi).mpr
  rw [mul_comm (residue q y j)]
  exact ray_cross (q := q) hN x y hp i j

private lemma ray_residue_card {N q : ℕ} [Fact q.Prime] (hN : 0 < N)
    (P : ℝ × ℝ) (S : Finset (SampleBox N)) (V : Finset (Fin 3 → ZMod q))
    (hcap : AuxiliaryCap.IsCap (V : Set (Fin 3 → ZMod q)))
    (hzero : (0 : Fin 3 → ZMod q) ∉ V)
    (hS : ∀ x ∈ S, project x = P ∧ residue q x ∈ V) :
    (S.image (fun x => residue q x)).card ≤ 2 := by
  by_contra! h
  obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := Finset.two_lt_card_iff.mp h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hxp, hxv⟩ := hS x hx
  obtain ⟨hyp, hyv⟩ := hS y hy
  obtain ⟨hzp, hzv⟩ := hS z hz
  have hxn : residue q x ≠ 0 := fun h0 => hzero (h0 ▸ hxv)
  obtain ⟨c, hc⟩ := ray_residue_multiple hN x y (hxp.trans hyp.symm) hxn
  obtain ⟨d, hd⟩ := ray_residue_multiple hN x z (hxp.trans hzp.symm) hxn
  apply hcap _ hxv _ hyv _ hzv huv huw hvw
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨0, residue q x, ?_⟩
  intro t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl
  · refine ⟨1, ?_⟩
    change residue q x = (1 : ZMod q) • residue q x + 0
    rw [one_smul, add_zero]
  · refine ⟨c, ?_⟩
    change residue q y = c • residue q x + 0
    rw [add_zero]
    exact hc
  · refine ⟨d, ?_⟩
    change residue q z = d • residue q x + 0
    rw [add_zero]
    exact hd

private lemma ray_single_crt_card {h q L : ℕ} [NeZero h] [NeZero q]
    (hc : h.Coprime q) (hL : 0 < L)
    (P : ℝ × ℝ) (a : Fin 3 → ZMod h) (b : Fin 3 → ZMod q)
    (S : Finset (SampleBox (L * (h * q))))
    (hS : ∀ x ∈ S, project x = P ∧ residue h x = a ∧ residue q x = b) :
    S.card ≤ L := by
  let N := L * (h * q)
  have hN : 0 < N := Nat.mul_pos hL (Nat.mul_pos (NeZero.pos h) (NeZero.pos q))
  let s : ℤ := samplingShift N 2
  let T := {z : Set.Ico s (s + (L * (h * q) : ℕ)) //
    (z.val : ZMod h) = a 2 ∧ (z.val : ZMod q) = b 2}
  let f : ↥S → T := fun x => ⟨x.val 2, congrFun (hS x.val x.property).2.1 2,
    congrFun (hS x.val x.property).2.2 2⟩
  have hf : Function.Injective f := by
    intro x y he
    have hh : (x.val 2).val = (y.val 2).val :=
      congrArg (fun z : T => z.val.val) he
    have hp := (hS x.val x.property).1.trans (hS y.val y.property).1.symm
    apply Subtype.ext
    funext i
    apply Subtype.ext
    have hcross := ray_cross_height hN x.val y.val hp i
    rw [hh] at hcross
    exact mul_right_cancel₀ (ray_height_ne_zero hN y.val) hcross
  let e : T ≃ Fin L := CRT.intCRTLiftEquiv h q L hc s (a 2) (b 2)
  have hcount := Fintype.card_le_of_injective (e ∘ f) (e.injective.comp hf)
  simpa only [Fintype.card_coe, Fintype.card_fin] using hcount

/-- A fixed projection gives one line in the residue field. The cap allows
two residues on this line and the CRT gives at most L heights per residue. -/
theorem project_fiber_card_le {h q L : ℕ} [NeZero h] [Fact q.Prime]
    (hc : h.Coprime q) (hL : 0 < L) (P : ℝ × ℝ) (a : Fin 3 → ZMod h)
    (V : Finset (Fin 3 → ZMod q))
    (hcap : AuxiliaryCap.IsCap (V : Set (Fin 3 → ZMod q)))
    (hzero : (0 : Fin 3 → ZMod q) ∉ V) :
    (Finset.univ.filter (fun y : SampleBox (L * (h * q)) =>
      project y = P ∧ residue h y = a ∧ residue q y ∈ V)).card ≤ 2 * L := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  let N := L * (h * q)
  have hN : 0 < N := Nat.mul_pos hL (Nat.mul_pos (NeZero.pos h) (NeZero.pos q))
  let S := Finset.univ.filter (fun y : SampleBox N =>
    project y = P ∧ residue h y = a ∧ residue q y ∈ V)
  let f : SampleBox N → Fin 3 → ZMod q := fun y => residue q y
  have hS (y : SampleBox N) (hy : y ∈ S) :
      project y = P ∧ residue h y = a ∧ residue q y ∈ V :=
    (Finset.mem_filter.mp hy).2
  have hcard : (S.image f).card ≤ 2 :=
    ray_residue_card hN P S V hcap hzero (fun y hy => ⟨(hS y hy).1, (hS y hy).2.2⟩)
  change S.card ≤ 2 * L
  rw [Finset.card_eq_sum_card_image f S]
  calc
    _ ≤ ∑ _b ∈ S.image f, L := by
      apply Finset.sum_le_sum
      intro b _
      apply ray_single_crt_card hc hL P a b
      intro y hy
      obtain ⟨hyS, hyb⟩ := Finset.mem_filter.mp hy
      exact ⟨(hS y hyS).1, (hS y hyS).2.1, hyb⟩
    _ = (S.image f).card * L := by simp
    _ ≤ 2 * L := Nat.mul_le_mul_right L hcard

#print axioms project_fiber_card_le

end
end Heilbronn.Giraudin

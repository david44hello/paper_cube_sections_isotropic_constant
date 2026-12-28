-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Inputs.Published
@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace CubeSections.BL

variable {d r : ℕ}

private theorem gaussian_change (F : E d → E d) (L : E d → E d →L[ℝ] E d)
    (hi : Function.Injective F) (hf : ∀ x, HasFDerivAt F (L x) x) :
    Integrable (fun x => |(L x).det| * exp (-π * ‖F x‖^2)) ∧
    (∫ x, |(L x).det| * exp (-π * ‖F x‖^2)) ≤ 1 := by
  let g (y : E d) := exp (-π * ‖y‖^2)
  have hg : (∫ y, g y) = 1 := by
    unfold g
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm Real.pi_pos,
      div_self Real.pi_pos.ne', Real.one_rpow]
  have hint : Integrable g := Integrable.of_integral_ne_zero (hg ▸ one_ne_zero)
  have h : ∀ x ∈ (univ : Set (E d)), HasFDerivWithinAt F (L x) univ x :=
    fun x _ => (hf x).hasFDerivWithinAt
  constructor
  · have hi' := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume MeasurableSet.univ h hi.injOn g).mp hint.integrableOn
    simpa only [smul_eq_mul, integrableOn_univ, g] using hi'
  · have he := integral_image_eq_integral_abs_det_fderiv_smul
      volume MeasurableSet.univ h hi.injOn g
    rw [setIntegral_univ] at he
    exact he.ge.trans ((setIntegral_le_integral hint (Eventually.of_forall fun x =>
      (exp_pos _).le)).trans hg.le)

private theorem weight_product (c a b t : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 ≤ b i) (D n : ℝ) (hd : (∏ i, a i ^ c i) ≤ D)
    (hn : n ≤ ∑ i, c i * (t i)^2) :
    (∏ i, (b i * (exp (-π * (t i)^2) * a i)) ^ (c i)) ≤
      (∏ i, b i ^ (c i)) * (D * exp (-π * n)) := by
  have he (i : Fin r) : (b i * (exp (-π * (t i)^2) * a i)) ^ (c i) =
      b i ^ c i * (a i ^ c i * exp (-π * (c i * (t i)^2))) := by
    rw [Real.mul_rpow (hb i) (mul_nonneg (exp_pos _).le (ha i).le),
      Real.mul_rpow (exp_pos _).le (ha i).le, ← Real.exp_mul,
      mul_comm (exp _), show -π * (t i)^2 * c i = -π * (c i * (t i)^2) by ring]
  simp_rw [he]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum,
    ← Finset.mul_sum]
  have h0 := Finset.prod_nonneg (s := Finset.univ) (fun i _ => Real.rpow_nonneg (ha i).le (c i))
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hd (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hn (neg_nonpos.mpr pi_pos.le)))
      (exp_pos _).le (h0.trans hd))
    (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hb i) _)

/-- The Gaussian transport argument for a positive continuous family,
given the transport identities and the two pointwise frame estimates. -/
theorem transport_bound (v : Fin r → E d) (c : Fin r → ℝ)
    (f : Fin r → ℝ → ℝ) (hf : ∀ i t, 0 < f i t) (hcont : ∀ i, Continuous (f i))
    (T a : Fin r → ℝ → ℝ) (ha : ∀ i t, 0 < a i t)
    (he : ∀ i t, f i t = (∫ x, f i x) * (exp (-π * (T i t)^2) * a i t))
    (F : E d → E d) (L : E d → E d →L[ℝ] E d)
    (hi : Function.Injective F) (hf' : ∀ x, HasFDerivAt F (L x) x)
    (hd : ∀ x, (∏ i, (a i ⟪v i,x⟫_ℝ) ^ (c i)) ≤ |(L x).det|)
    (hn : ∀ x, ‖F x‖^2 ≤ ∑ i, c i * (T i ⟪v i,x⟫_ℝ)^2) :
    Integrable (fun y : E d => ∏ i, (f i ⟪v i,y⟫_ℝ) ^ c i) ∧
    (∫ y : E d, ∏ i, (f i ⟪v i,y⟫_ℝ) ^ c i) ≤ ∏ i, (∫ t, f i t) ^ c i := by
  let g (x : E d) := ∏ i, (f i ⟪v i,x⟫_ℝ) ^ c i
  let b (i : Fin r) := ∫ t, f i t
  let B := ∏ i, b i ^ c i
  let G (x : E d) := |(L x).det| * exp (-π * ‖F x‖^2)
  obtain ⟨hG,hG1⟩ := gaussian_change F L hi hf'
  have hb (i : Fin r) : 0 ≤ b i := integral_nonneg (fun t => (hf i t).le)
  have hB : 0 ≤ B := Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hb i) _
  have hle (x : E d) : g x ≤ B * G x := by
    unfold g
    conv_lhs => arg 2; ext i; rw [he i ⟪v i,x⟫_ℝ]
    exact weight_product c (fun i => a i ⟪v i,x⟫_ℝ) b
      (fun i => T i ⟪v i,x⟫_ℝ) (fun i => ha i _) hb _ _ (hd x) (hn x)
  have hg : Continuous g := by
    apply continuous_finsetProd
    intro i _
    exact ((hcont i).comp (continuous_const.inner continuous_id)).rpow_const
      (fun x => Or.inl (hf i _).ne')
  have hint : Integrable g := by
    apply (hG.const_mul B).mono' hg.aestronglyMeasurable
    filter_upwards with x
    have hx : 0 ≤ g x := Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hf i _).le _
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
    exact hle x
  refine ⟨hint, (integral_mono hint (hG.const_mul B) hle).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_of_le_one_right hB hG1

end CubeSections.BL

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import CubeSections.Analysis
public import CubeSections.Sinc

@[expose] public section
noncomputable section

open Real MeasureTheory Filter
open scoped Topology

namespace CubeSections.LocalCLT

/-- Real Fourier integral for the scalar term in the enlarged section. -/
def d (s : ℝ) (q : ℕ) (x : ℝ) : ℝ :=
  (∫ t : ℝ, cos (t*x) * sinc (√(3*s/q)*t)^q) / (2*π)

def a (s : ℝ) : ℝ := (√(2*π*s))⁻¹

theorem ha (s : ℝ) (hs : 0 < s) : a s ≠ 0 := by
  unfold a
  positivity

theorem measurable_d (s : ℝ) (q : ℕ) : Measurable (d s q) := by
  have h : Continuous (fun p : ℝ × ℝ => cos (p.2*p.1) * sinc (√(3*s/q)*p.2)^q) := by
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.div_const _

theorem hd (s : ℝ) (_hs : 0 < s) : ∀ᶠ q in atTop, Measurable (d s q) :=
  .of_forall (measurable_d s)

private lemma sinc_abs_eq (u : ℝ) : sinc |u| = sinc u := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_nonpos hu, sinc_neg]

theorem sinc_lower (u : ℝ) : 1 - u^2 / 6 ≤ sinc u := by
  rw [← sinc_abs_eq, ← sq_abs u]
  by_cases hu : u = 0
  · simp [hu]
  have h := abs_pos.mpr hu
  rw [sinc_of_ne_zero h.ne', le_div_iff₀ h]
  linarith only [sin_ge_sub_cube h.le]

theorem sinc_upper {u : ℝ} (hu : |u| < π) : sinc u ≤ exp (-u^2 / 6) := by
  by_cases h : u = 0
  · simp [h]
  have hp := abs_pos.mpr h
  rw [← sinc_abs_eq, sinc_of_ne_zero hp.ne', ← sq_abs u]
  exact (Sinc.sinc_gaussian_quartic _ hp hu).trans
    (exp_le_exp.mpr (sub_le_self _ (by positivity)))

private lemma scaled_sq {s : ℝ} (hs : 0 ≤ s) (q : ℕ) (t : ℝ) :
    (√(3*s/q)*t)^2 = 3*s/q*t^2 := by
  rw [mul_pow, sq_sqrt (by positivity)]

/-- Pointwise convergence by squeezing between the Euler powers and the Gaussian. -/
theorem tendsto_sinc_pow {s : ℝ} (hs : 0 < s) (t : ℝ) :
    Tendsto (fun q : ℕ => sinc (√(3*s/q)*t)^q) atTop (𝓝 (exp (-(s/2)*t^2))) := by
  have hz : Tendsto (fun q : ℕ => √(3*s/q)*t) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := 3*s)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).sqrt.mul_const t
  have hsmall : ∀ᶠ q : ℕ in atTop, |√(3*s/q)*t| < 1 :=
    hz.abs.eventually (gt_mem_nhds (by simp))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (Real.tendsto_one_add_div_pow_exp (-(s/2)*t^2)) tendsto_const_nhds ?_ ?_
  · filter_upwards [hsmall] with q hq
    have he : 1 + -(s/2)*t^2/q = 1 - (√(3*s/q)*t)^2/6 := by
      rw [scaled_sq hs.le]
      ring
    rw [he]
    exact pow_le_pow_left₀ (by nlinarith [sq_abs (√(3*s/q)*t), abs_nonneg (√(3*s/q)*t)])
      (sinc_lower _) q
  · filter_upwards [hsmall, eventually_gt_atTop 0] with q hq hq0
    have hu := hq.trans (by linarith [pi_gt_three] : (1 : ℝ) < π)
    refine (pow_le_pow_left₀ (sinc_pos hu).le (sinc_upper hu) q).trans_eq ?_
    rw [← exp_natCast_mul, scaled_sq hs.le]
    congr 1
    have hq' : (q : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- Squared form of the global rational estimate for sinc. -/
theorem sinc_sq_le (u : ℝ) : sinc u ^ 2 ≤ (1 + u^2/3)⁻¹ := by
  by_cases h : |u| < π
  · calc
      _ ≤ exp (-u^2/6) ^ 2 := pow_le_pow_left₀ (sinc_pos h).le (sinc_upper h) _
      _ = (exp (u^2/3))⁻¹ := by
        rw [← exp_natCast_mul, ← exp_neg]
        congr 1
        push_cast
        ring
      _ ≤ _ := by
        exact inv_anti₀ (by positivity) (by linarith [add_one_le_exp (u^2/3)])
  · have hbig : 3 ≤ |u| := pi_gt_three.le.trans (le_of_not_gt h)
    have hu : u ≠ 0 := abs_pos.mp (by linarith)
    have hu' : 1 + u^2/3 ≤ u^2 := by nlinarith [sq_abs u]
    rw [sinc_of_ne_zero hu, div_pow]
    calc
      _ ≤ 1 / u^2 := div_le_div_of_nonneg_right
        (by nlinarith [sin_sq_add_cos_sq u, sq_nonneg (cos u)]) (sq_nonneg _)
      _ ≤ _ := by
        rw [← one_div]
        exact one_div_le_one_div_of_le (by positivity) hu'

private lemma bernoulli_four {v : ℝ} (hv : 0 ≤ v) {q : ℕ} (hq : 4 ≤ q) :
    (1 + v/4)^4 ≤ (1 + v/q)^q := by
  have hq' : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have h : 1 + v/4 ≤ (1 + v/q)^((q : ℝ)/4) := by
    rw [show v/4 = ((q : ℝ)/4)*(v/q) by field_simp]
    exact one_add_mul_self_le_rpow_one_add (by linarith [show 0 ≤ v/q by positivity])
      (by linarith)
  refine (pow_le_pow_left₀ (by positivity) h 4).trans_eq ?_
  rw [← Real.rpow_mul_natCast (by positivity), show ((q : ℝ)/4) * (↑(4 : ℕ) : ℝ) = q by
    push_cast; ring, Real.rpow_natCast]

/-- The envelope of Section 6, uniform over all copy counts at least four. -/
theorem sinc_pow_bound {s : ℝ} (hs : 0 ≤ s) {q : ℕ} (hq : 4 ≤ q) (t : ℝ) :
    |sinc (√(3*s/q)*t)^q| ≤ ((1 + s*t^2/4)^2)⁻¹ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, ← pow_mul, mul_comm q, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (sinc_sq_le _) q).trans ?_
  rw [scaled_sq hs, show 3*s/q*t^2/3 = s*t^2/q by ring,
    inv_pow, inv_pow, ← pow_mul]
  exact inv_anti₀ (by positivity) (bernoulli_four (by positivity) hq)

theorem integrable_envelope {s : ℝ} (hs : 0 < s) :
    Integrable (fun t : ℝ => ((1 + s*t^2/4)^2)⁻¹) := by
  have h := integrable_inv_one_add_mul_sq (show √(s/4) ≠ 0 by positivity)
  refine h.mono' (by fun_prop) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, sq_sqrt (by positivity)]
  apply inv_anti₀ (by positivity)
  nlinarith [show 0 ≤ s*t^2 by positivity, sq_nonneg (s*t^2)]

theorem integrable_sinc_pow {s : ℝ} (hs : 0 < s) {q : ℕ} (hq : 4 ≤ q) :
    Integrable (fun t : ℝ => sinc (√(3*s/q)*t)^q) := by
  refine (integrable_envelope hs).mono' (by fun_prop) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  exact sinc_pow_bound hs.le hq t

/-- Product of the scalar characteristic functions in any finite number of coordinates. -/
theorem integrable_sinc_prod (ι : Type*) [Fintype ι] {s : ℝ} (hs : 0 < s)
    {q : ℕ} (hq : 4 ≤ q) :
    Integrable (fun t : ι → ℝ => ∏ i, sinc (√(3*s/q)*t i)^q) :=
  Integrable.fintype_prod (μ := fun _ : ι => volume)
    (f := fun _ t => sinc (√(3*s/q)*t)^q) (fun _ => integrable_sinc_pow hs hq)

theorem integrable_sinc_prod_euclidean (ι : Type*) [Fintype ι] {s : ℝ} (hs : 0 < s)
    {q : ℕ} (hq : 4 ≤ q) :
    Integrable (fun t : EuclideanSpace ℝ ι => ∏ i, sinc (√(3*s/q)*t i)^q) :=
  (PiLp.volume_preserving_ofLp ι).integrable_comp_of_integrable (integrable_sinc_prod ι hs hq)

private lemma integrable_cos_mul {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    Integrable (fun t : ℝ => cos (t*x) * f t) :=
  hf.bdd_mul (c := 1) (by fun_prop)
    (.of_forall fun t => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)

theorem integrable_cos_mul_sinc_pow {s : ℝ} (hs : 0 < s) {q : ℕ} (hq : 4 ≤ q) (x : ℝ) :
    Integrable (fun t : ℝ => cos (t*x) * sinc (√(3*s/q)*t)^q) :=
  integrable_cos_mul (integrable_sinc_pow hs hq) x

/-- Convergence in L¹ on the Fourier side. -/
theorem tendsto_integral_error {s : ℝ} (hs : 0 < s) :
    Tendsto (fun q : ℕ => ∫ t : ℝ, ‖sinc (√(3*s/q)*t)^q - exp (-(s/2)*t^2)‖)
      atTop (𝓝 0) := by
  have hg := integrable_exp_neg_mul_sq (show 0 < s/2 by positivity)
  rw [← integral_zero ℝ ℝ (μ := volume)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => ((1 + s*t^2/4)^2)⁻¹ + exp (-(s/2)*t^2))
    ?_ ?_ ((integrable_envelope hs).add hg) ?_
  · exact .of_forall fun q => by fun_prop
  · filter_upwards [eventually_ge_atTop 4] with q hq
    filter_upwards with t
    rw [norm_norm]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [Real.norm_eq_abs]
      exact sinc_pow_bound hs.le hq t
    · rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  · filter_upwards with t
    simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp (tendsto_sinc_pow hs t)

/-- The real cosine transform at the angular frequency x. -/
theorem integral_cos_gaussian {b : ℝ} (hb : 0 < b) (x : ℝ) :
    (∫ t : ℝ, cos (t*x) * exp (-b*t^2)) = √(π/b) * exp (-x^2/(4*b)) := by
  have hb' : 0 < (b : ℂ).re := hb
  let F := fun t : ℝ => Complex.exp (Complex.I * x * t) * Complex.exp (-(b : ℂ)*t^2)
  have hf : Integrable F := by
    refine (integrable_cexp_neg_mul_sq hb').bdd_mul (c := 1) (by fun_prop) ?_
    filter_upwards with t
    simp [Complex.norm_exp]
  have he : (∫ t : ℝ, F t) = ↑(√(π/b) * exp (-x^2/(4*b))) := by
    unfold F
    rw [fourierIntegral_gaussian hb' (x : ℂ), Real.sqrt_eq_rpow,
      Complex.ofReal_mul, Complex.ofReal_cpow (by positivity), Complex.ofReal_exp]
    push_cast
    rfl
  calc
    _ = ∫ t : ℝ, RCLike.re (F t) := by
      apply integral_congr_ae
      filter_upwards with t
      simp [F, Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im, sq, mul_comm]
    _ = _ := by rw [integral_re hf, he]; rfl

theorem gaussian_formula {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (∫ t : ℝ, cos (t*x) * exp (-(s/2)*t^2)) / (2*π) =
      a s * exp (-x^2/(2*s)) := by
  rw [integral_cos_gaussian (by positivity), show 4*(s/2) = 2*s by ring, mul_div_right_comm]
  congr 1
  unfold a
  rw [div_eq_iff (by positivity), mul_comm (√(2*π*s))⁻¹, ← div_eq_mul_inv,
    eq_div_iff (by positivity), ← sqrt_mul (by positivity),
    show π/(s/2)*(2*π*s) = (2*π)^2 by field_simp, sqrt_sq (by positivity)]

/-- The error bound on the real side is independent of x. -/
theorem dist_d_le {s : ℝ} (hs : 0 < s) {q : ℕ} (hq : 4 ≤ q) (x : ℝ) :
    dist (d s q x) (a s * exp (-x^2/(2*s))) ≤
      (∫ t : ℝ, ‖sinc (√(3*s/q)*t)^q - exp (-(s/2)*t^2)‖) / (2*π) := by
  have hg := integrable_exp_neg_mul_sq (show 0 < s/2 by positivity)
  rw [d, ← gaussian_formula hs, dist_eq_norm, ← sub_div, norm_div,
    Real.norm_eq_abs (2*π), abs_of_pos (by positivity),
    ← integral_sub (integrable_cos_mul_sinc_pow hs hq x) (integrable_cos_mul hg x)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply norm_integral_le_of_norm_le ((integrable_sinc_pow hs hq).sub hg).norm
  filter_upwards with t
  rw [← mul_sub, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)

/-- The uniform scalar limit required by Tilt.marginal_of_slicing. -/
theorem hclt (s : ℝ) (hs : 0 < s) :
    TendstoUniformly (d s) (fun x => a s * exp (-x^2/(2*s))) atTop := by
  have h := (tendsto_integral_error hs).div_const (2*π)
  rw [zero_div] at h
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop 4, h.eventually (gt_mem_nhds hε)] with q hq he x
  rw [dist_comm]
  exact (dist_d_le hs hq x).trans_lt he

end CubeSections.LocalCLT

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Probability.Moments.SubGaussian
public import CubeSections.Geometry

@[expose] public section
noncomputable section

namespace CubeSections.SharpEnergy

open Real MeasureTheory Set ProbabilityTheory Filter
open scoped Topology

/-- The bounded polynomial in the energy estimate. -/
def B (c β u : ℝ) : ℝ := (1-u^2) * (β-u^2*(1-u^2)/(2*c))

/-- The scalar factor of §4. -/
def F (c β t : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, exp (-t^2 * B c β u / c)

theorem F_nonneg (c β t : ℝ) : 0 ≤ F c β t :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => (exp_pos _).le

theorem B_mem {c u : ℝ} (hc : 0.994 ≤ c) (hu : u ∈ Icc (0 : ℝ) 1) :
    B c 0.15 u ∈ Icc (0 : ℝ) 0.15 := by
  have hc' : 0 < c := by linarith
  have hu' : 0 ≤ 1 - u^2 := by nlinarith [hu.1, hu.2]
  have h : u^2 * (1-u^2) / (2*c) ≤ 0.15 := by
    rw [div_le_iff₀ (by positivity : 0 < 2*c)]
    nlinarith [sq_nonneg (u^2 - 1/2)]
  refine ⟨mul_nonneg hu' (sub_nonneg.mpr h), ?_⟩
  calc B c 0.15 u ≤ 1 * 0.15 :=
        mul_le_mul (by nlinarith) (sub_le_self _ (by positivity)) (sub_nonneg.mpr h) zero_le_one
       _ = _ := one_mul _

theorem B_mean (c β : ℝ) :
    (∫ u in (0:ℝ)..1, B c β u) = 2*β/3 - 4/(105*c) := by
  have he : B c β = fun u => β - (β + 1/(2*c))*u^2 + (1/c)*u^4 - (1/(2*c))*u^6 := by
    funext u
    simp only [B, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he, intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_sub]
  · simp only [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Hoeffding's lemma with the mean put back into the exponent. -/
theorem mgf_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℝ → ℝ}
    {β : ℝ} (hm : AEMeasurable X μ) (hb : ∀ᵐ x ∂μ, X x ∈ Icc 0 β) (t : ℝ) :
    mgf X μ t ≤ exp (t * (∫ x, X x ∂μ) + β^2*t^2/8) := by
  have h := (hasSubgaussianMGF_of_mem_Icc hm hb).mgf_le t
  let m := ∫ x, X x ∂μ
  calc
    mgf X μ t = mgf (fun x => X x - m) μ t * exp (t*m) := by
      rw [← mgf_add_const]
      simp
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
      rw [← exp_add, exp_le_exp]
      simp [m, Real.norm_eq_abs, div_pow, sq_abs]
      linarith

/-- The exponential moment estimate before restricting the range of z. -/
theorem F_le {c : ℝ} (hc : 0.994 ≤ c) (t : ℝ) :
    F c 0.15 t ≤ exp ((-t^2/c) * (0.1 - 4/(105*c)) + 0.15^2 * (-t^2/c)^2/8) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hm : AEMeasurable (B c 0.15) μ := by
    unfold B
    exact (by fun_prop : Continuous _).aemeasurable
  have hb : ∀ᵐ u ∂μ, B c 0.15 u ∈ Icc 0 (0.15 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact B_mem hc (Ioc_subset_Icc_self hu)
  have he : (∫ u, B c 0.15 u ∂μ) = 0.1 - 4/(105*c) := by
    unfold μ
    rw [← intervalIntegral.integral_of_le zero_le_one, B_mean]
    norm_num
  have h := mgf_le hm hb (-t^2/c)
  rw [he] at h
  refine le_trans (le_of_eq ?_) h
  rw [F, intervalIntegral.integral_of_le zero_le_one, mgf]
  apply integral_congr_ae
  filter_upwards with u
  congr 1
  ring

theorem F_rpow_le {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0.994 ≤ c) (z : ℝ) :
    (F c 0.15 (√ρ * z)) ^ (c/ρ) ≤
      exp (-(0.1 - 4/(105*c) - 0.15^2*z^2/(8*(c/ρ))) * z^2) := by
  have hc' : 0 < c := by linarith
  refine (Real.rpow_le_rpow (F_nonneg _ _ _) (F_le hc _) (div_pos hc' hρ).le).trans ?_
  rw [← Real.exp_mul, mul_pow, Real.sq_sqrt hρ.le]
  apply le_of_eq
  congr 1
  field_simp
  ring

theorem sharp_rate {c p z : ℝ} (hc : 0.994 ≤ c) (hp : 165 ≤ p) (hz : |z| ≤ 20) :
    0.0548 ≤ 0.1 - 4/(105*c) - 0.15^2*z^2/(8*p) := by
  have hc' : 0 < c := by linarith
  have hp' : 0 < p := by linarith
  have h₁ : 4/(105*c) ≤ 4/(105*0.994) := by gcongr
  have hz' : z^2 ≤ 20^2 := by simpa using (pow_le_pow_left₀ (abs_nonneg z) hz 2)
  have h₂ : 0.15^2*z^2/(8*p) ≤ 0.15^2*20^2/(8*165) := by gcongr
  linarith

/-- The sharp Gaussian majorant for the central part of the scalar integral. -/
theorem central {ρ z : ℝ} (hρ : 0 < ρ) (hm : ρ ≤ 0.006) (hz : |z| ≤ 20) :
    (F (1-ρ) 0.15 (√ρ * z)) ^ ((1-ρ)/ρ) ≤ exp (-0.0548 * z^2) := by
  have hc : 0.994 ≤ 1-ρ := by linarith
  have hp : 165 ≤ (1-ρ)/ρ := (le_div_iff₀ hρ).mpr (by linarith)
  refine (F_rpow_le hρ hc z).trans (Real.exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_right (neg_le_neg (sharp_rate hc hp hz)) (sq_nonneg _)

/-- The polynomial tail in §4, with the fixed exponent 165. -/
def tail (z : ℝ) : ℝ := (1 + 0.012*z^2/165) ^ (-165 : ℤ)

theorem tail_nonneg (z : ℝ) : 0 ≤ tail z := by
  unfold tail
  positivity

def weightedTail (z : ℝ) := z / 20 * tail z

private def primitive (z : ℝ) : ℝ :=
  -(165/(2*164*0.012*20)) * (1 + 0.012*z^2/165) ^ (-164 : ℤ)

private theorem deriv_primitive (x : ℝ) : HasDerivAt primitive (weightedTail x) x := by
  have h : HasDerivAt (fun y : ℝ => 1 + 0.012*y^2/165) (0.012*(2*x)/165) x := by
    simpa using ((((hasDerivAt_id' x).pow 2).const_mul (0.012:ℝ)).div_const 165).const_add 1
  have hd := ((hasDerivAt_zpow (-164 : ℤ) (1 + 0.012*x^2/165)
    (Or.inl (by positivity))).comp x h).const_mul (-(165/(2*164*0.012*20)))
  convert hd using 1
  · rfl
  unfold weightedTail tail
  rw [show (-164 : ℤ) - 1 = -165 by decide]
  generalize (1 + 0.012*x^2/165) ^ (-165 : ℤ) = w
  norm_num
  ring

private theorem primitive_tendsto : Tendsto primitive atTop (𝓝 0) := by
  have ht : Tendsto (fun z : ℝ => 1 + 0.012*z^2/165) atTop atTop := by
    refine tendsto_atTop_mono (f := fun z : ℝ => (0.012/165)*z^2) (fun z => ?_) ?_
    · linarith
    · exact (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num)
  have h := (tendsto_zpow_atTop_zero (by decide : (-164:ℤ) < 0)).comp ht
  unfold primitive
  simpa only [Function.comp_def, mul_zero] using
    h.const_mul (-(165/(2*164*0.012*20)))

private theorem weightedTail_nonneg (x : ℝ) (hx : x ∈ Ioi (20 : ℝ)) :
    0 ≤ weightedTail x :=
  mul_nonneg (div_nonneg (le_trans (by norm_num) (mem_Ioi.mp hx).le) (by norm_num))
    (tail_nonneg x)

private theorem weightedTail_integrable : IntegrableOn weightedTail (Ioi 20) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun x _ => deriv_primitive x)
    weightedTail_nonneg primitive_tendsto

theorem tail_integral_le : (∫ z in Ioi (20:ℝ), z / 20 * tail z) ≤ 0.02 := by
  change (∫ z in Ioi (20:ℝ), weightedTail z) ≤ _
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => deriv_primitive x)
    weightedTail_nonneg primitive_tendsto]
  norm_num [primitive]

theorem gaussian_integral_le : (∫ z : ℝ, exp (-0.0548 * z^2)) ≤ 7.58 := by
  rw [integral_gaussian, Real.sqrt_le_iff]
  exact ⟨by norm_num, by rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.0548)]; linarith [Real.pi_lt_d4]⟩

theorem F_continuous (c β : ℝ) : Continuous (F c β) := by
  unfold F
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry B
  fun_prop

def rightTail (z : ℝ) := (Ioi (20:ℝ)).indicator weightedTail z

private theorem right_integrable : Integrable rightTail :=
  (integrable_indicator_iff measurableSet_Ioi).mpr weightedTail_integrable

private theorem left_integrable : Integrable (fun z => rightTail (-z)) := by
  simpa using right_integrable.comp_mul_left' (by norm_num : (-1 : ℝ) ≠ 0)

private theorem right_nonneg (z : ℝ) : 0 ≤ rightTail z := by
  by_cases hz : z ∈ Ioi (20:ℝ)
  · rw [rightTail, indicator_of_mem hz]
    exact weightedTail_nonneg z hz
  · rw [rightTail, indicator_of_notMem hz]

private theorem tail_le_right {z : ℝ} (hz : 20 < z) : tail z ≤ rightTail z := by
  rw [rightTail, indicator_of_mem (mem_Ioi.mpr hz), weightedTail]
  exact le_mul_of_one_le_left (tail_nonneg z) (by linarith)

/-- Gaussian on the full line plus the two weighted tails. -/
def majorant (z : ℝ) : ℝ := exp (-0.0548 * z^2) + rightTail z + rightTail (-z)

theorem majorant_integrable : Integrable majorant :=
  ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 0.0548)).add
    right_integrable).add left_integrable

theorem integral_majorant_le : (∫ z, majorant z) ≤ 7.62 := by
  have hr : (∫ z, rightTail z) ≤ 0.02 := by
    unfold rightTail
    rw [integral_indicator measurableSet_Ioi]
    exact tail_integral_le
  have hl : (∫ z, rightTail (-z)) = ∫ z, rightTail z := by
    simpa using Measure.integral_comp_mul_left rightTail (-1)
  have hg := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 0.0548)
  have hgr : Integrable (fun z : ℝ => exp (-0.0548 * z^2) + rightTail z) := hg.add right_integrable
  unfold majorant
  rw [integral_add hgr left_integrable,
    integral_add hg right_integrable, hl]
  linarith [gaussian_integral_le]

/-- The integrand of the second Brascamp–Lieb factor at β = 0.15. -/
def integrand (ρ z : ℝ) : ℝ := (F (1-ρ) 0.15 (√ρ * z)) ^ ((1-ρ)/ρ)

theorem integrand_nonneg (ρ z : ℝ) : 0 ≤ integrand ρ z :=
  Real.rpow_nonneg (F_nonneg _ _ _) _

theorem integrand_measurable (ρ : ℝ) : Measurable (integrand ρ) := by
  unfold integrand
  exact ((F_continuous _ _).measurable.comp (by fun_prop : Measurable (fun z : ℝ => √ρ*z))).pow
    measurable_const

variable {ρ : ℝ}

theorem integrand_le (hρ : 0 < ρ) (hm : ρ ≤ 0.006)
    (ht : ∀ z, 20 < |z| → integrand ρ z ≤ tail z) (z : ℝ) :
    integrand ρ z ≤ majorant z := by
  unfold majorant
  by_cases hz : |z| ≤ 20
  · exact (central hρ hm hz).trans ((le_add_of_nonneg_right (right_nonneg z)).trans
      (le_add_of_nonneg_right (right_nonneg (-z))))
  refine (ht z (lt_of_not_ge hz)).trans ?_
  have he := (exp_pos (-0.0548 * z^2)).le
  rcases lt_abs.mp (lt_of_not_ge hz) with hp | hn
  · exact (tail_le_right hp).trans ((le_add_of_nonneg_left he).trans
      (le_add_of_nonneg_right (right_nonneg (-z))))
  · have hneg : tail z = tail (-z) := by simp [tail]
    rw [hneg]
    exact (tail_le_right (by linarith : 20 < -z)).trans
      (le_add_of_nonneg_left (add_nonneg he (right_nonneg z)))

theorem integrand_integrable (hρ : 0 < ρ) (hm : ρ ≤ 0.006)
    (ht : ∀ z, 20 < |z| → integrand ρ z ≤ tail z) : Integrable (integrand ρ) := by
  apply majorant_integrable.mono' (integrand_measurable ρ).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg (integrand_nonneg ρ z)]
  exact integrand_le hρ hm ht z

/-- The §4 integral estimate needs only the exterior pointwise inequality. -/
theorem J_le (hρ : 0 < ρ) (hm : ρ ≤ 0.006)
    (ht : ∀ z, 20 < |z| → integrand ρ z ≤ tail z) :
    (∫ z, integrand ρ z) ≤ 7.62 :=
  (integral_mono (integrand_integrable hρ hm ht) majorant_integrable
    (integrand_le hρ hm ht)).trans integral_majorant_le

/-- Bernoulli at exponent p / 165 compares the variable and fixed tails. -/
theorem tail_comparison {p : ℝ} (hp : 165 ≤ p) (z : ℝ) :
    ((1 + 0.012*z^2/p)⁻¹) ^ p ≤ tail z := by
  have hp' : 0 < p := by linarith
  have hb : 1 + 0.012*z^2/165 ≤ (1 + 0.012*z^2/p) ^ (p/165) := by
    have h := one_add_mul_self_le_rpow_one_add
      (show -1 ≤ 0.012*z^2/p from (by norm_num : (-1:ℝ) ≤ 0).trans (by positivity))
      (show 1 ≤ p/165 by linarith)
    rw [show p/165 * (0.012*z^2/p) = 0.012*z^2/165 by field_simp] at h
    exact h
  have hpow := Real.rpow_le_rpow (by positivity) hb (by norm_num : (0:ℝ) ≤ 165)
  rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (by norm_num : (165:ℝ) ≠ 0)] at hpow
  rw [Real.inv_rpow (by positivity), tail, ← Real.rpow_intCast, Int.cast_neg, Real.rpow_neg
    (by positivity)]
  rw [Int.cast_ofNat]
  exact inv_anti₀ (by positivity) hpow

/-- Interface to the scalar F bound with α = 0.024 in §4. -/
theorem exterior_of_F_le (hρ : 0 < ρ) (hm : ρ ≤ 0.006) {z : ℝ}
    (hF : F (1-ρ) 0.15 (√ρ*z) ≤ (1 + 0.024*(√ρ*z)^2/(2*(1-ρ)))⁻¹) :
    integrand ρ z ≤ tail z := by
  have hp : 165 ≤ (1-ρ)/ρ := (le_div_iff₀ hρ).mpr (by linarith)
  refine le_trans ?_ (tail_comparison hp z)
  apply Real.rpow_le_rpow (F_nonneg _ _ _) _ (by linarith)
  have hc : 0 < 1-ρ := by linarith
  rw [show 0.012*z^2/((1-ρ)/ρ) = 0.024*(√ρ*z)^2/(2*(1-ρ)) by
    rw [mul_pow, Real.sq_sqrt hρ.le]
    field_simp
    ring]
  exact hF


/-! ### Closing the exterior estimate for the sharp parameters -/

theorem B_lower {c u : ℝ} (hc : 0.994 ≤ c) (hu : u ∈ Icc (0:ℝ) 1) :
    (1-u)*0.024 ≤ B c 0.15 u := by
  have hc' : 0 < c := by linarith
  have h : u^2*(1-u^2)/(2*c) ≤ 0.126 := by
    rw [div_le_iff₀ (by positivity : 0 < 2*c)]
    nlinarith [sq_nonneg (u^2 - 1/2)]
  exact mul_le_mul (by nlinarith [hu.1, hu.2]) (by linarith)
    (by norm_num) (by nlinarith [hu.1, hu.2])

/-- Integrate a rational upper bound on exp (-2 a (1-u)).
The antiderivative (u-1)/(1+a(1-u)) works even for a = 0. -/
theorem integral_exp_le {a : ℝ} (ha : 0 ≤ a) :
    (∫ u in (0:ℝ)..1, exp (-(a*(1-u) + a*(1-u)))) ≤ (1+a)⁻¹ := by
  let g := fun u : ℝ => ((1+a*(1-u))^2)⁻¹
  have hd (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : 0 < 1+a*(1-u) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha (sub_nonneg.mpr hu.2))
  have hi : IntervalIntegrable g volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    exact (by fun_prop : ContinuousOn (fun u : ℝ => (1+a*(1-u))^2) (Icc 0 1)).inv₀
      (fun u hu => pow_ne_zero _ (hd u hu).ne')
  have he : (∫ u in (0:ℝ)..1, g u) = (1+a)⁻¹ := by
    have hderiv (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) :
        HasDerivAt (fun x => (x-1)/(1+a*(1-x))) (g u) u := by
      rw [uIcc_of_le zero_le_one] at hu
      have h := ((hasDerivAt_id' u).sub_const 1).div
        ((((hasDerivAt_id' u).const_sub 1).const_mul a).const_add 1) (hd u hu).ne'
      convert h using 1
      dsimp [g]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi]
    simp [div_eq_mul_inv]
  rw [← he]
  apply intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _) hi
  intro u hu
  rw [Real.exp_neg, Real.exp_add, ← sq]
  exact inv_anti₀ (pow_pos (hd u hu) 2) (pow_le_pow_left₀ (hd u hu).le
    (by rw [add_comm]; exact Real.add_one_le_exp _) 2)

/-- The sharp choice α = 0.024 gives the needed rational tail directly. -/
theorem F_tail {c : ℝ} (hc : 0.994 ≤ c) (t : ℝ) :
    F c 0.15 t ≤ (1 + 0.024*t^2/(2*c))⁻¹ := by
  have hc' : 0 < c := by linarith
  refine le_trans ?_ (integral_exp_le (by positivity : 0 ≤ 0.024*t^2/(2*c)))
  unfold F
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by unfold B; fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun u hu => Real.exp_le_exp.mpr ?_)
  have h := mul_le_mul_of_nonneg_left (B_lower hc hu) (sq_nonneg t)
  field_simp
  linarith

theorem exterior (hρ : 0 < ρ) (hm : ρ ≤ 0.006) (z : ℝ) : integrand ρ z ≤ tail z :=
  exterior_of_F_le hρ hm (F_tail (by linarith) _)

theorem sharp_integrable (hρ : 0 < ρ) (hm : ρ ≤ 0.006) : Integrable (integrand ρ) :=
  integrand_integrable hρ hm (fun z _ => exterior hρ hm z)

/-- The full sharp scalar bound for every nonzero column of weight at most 0.006. -/
theorem sharp_J_le (hρ : 0 < ρ) (hm : ρ ≤ 0.006) :
    (∫ z : ℝ, (F (1-ρ) 0.15 (√ρ*z)) ^ ((1-ρ)/ρ)) ≤ 7.62 :=
  J_le hρ hm (fun z _ => exterior hρ hm z)


end CubeSections.SharpEnergy

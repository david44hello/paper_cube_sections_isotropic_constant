-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
public import CubeSections.Sinc

/-! The one-dimensional integral in the upper estimate of Proposition 2.1. -/

@[expose] public section
noncomputable section
namespace CubeSections.SincIntegral

open Real MeasureTheory Set

variable {p ρ : ℝ}

/-- The comparison on the positive ray away from the origin. -/
theorem sinc_rpow_le {t : ℝ} (ht : 0 < t) (hp : 0 ≤ p) :
    |sinc t| ^ p ≤ t ^ (-p) := by
  rw [sinc_of_ne_zero ht.ne', abs_div, abs_of_pos ht, Real.rpow_neg_eq_inv_rpow]
  apply Real.rpow_le_rpow (by positivity) _ hp
  rw [← one_div]
  exact div_le_div_of_nonneg_right (abs_sin_le_one t) ht.le

theorem continuous_abs_sinc_rpow (hp : 0 < p) :
    Continuous (fun t : ℝ => |sinc t| ^ p) :=
  continuous_sinc.abs.rpow_const (fun _ => Or.inr hp.le)

theorem integrableOn_abs_sinc_rpow_Ioi (hp : 1 < p) :
    IntegrableOn (fun t : ℝ => |sinc t| ^ p) (Ioi π) := by
  have h : 0 < p := by linarith
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -p) (by linarith) pi_pos)
    (continuous_abs_sinc_rpow h).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact sinc_rpow_le (pi_pos.trans ht) h.le

theorem integrable_abs_sinc_rpow (hp : 1 < p) :
    Integrable (fun t : ℝ => |sinc t| ^ p) := by
  have hright := integrableOn_abs_sinc_rpow_Ioi hp
  have hleft : IntegrableOn (fun t : ℝ => |sinc t| ^ p) (Iic (-π)) := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simp only [Function.comp_def, sinc_neg, neg_preimage, neg_Iic, neg_neg]
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hright
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := π), integrableOn_union,
    ← Iic_union_Ioc_eq_Iic (show -π ≤ π by linarith [pi_pos]), integrableOn_union]
  exact ⟨⟨hleft, (continuous_abs_sinc_rpow (by linarith : 0 < p)).integrableOn_Ioc⟩, hright⟩

theorem integral_abs_sinc_rpow_split (hp : 1 < p) :
    (∫ t : ℝ, |sinc t| ^ p) =
      (∫ t in Ioo (-π) π, |sinc t| ^ p) + 2 * ∫ t in Ioi π, |sinc t| ^ p := by
  have hi := integrable_abs_sinc_rpow hp
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := π),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hi.integrableOn hi.integrableOn,
      ← Iic_union_Ioc_eq_Iic (show -π ≤ π by linarith [pi_pos]),
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hi.integrableOn hi.integrableOn, integral_Ioc_eq_integral_Ioo,
      ← integral_comp_neg_Ioi]
  simp only [sinc_neg]
  ring

theorem integral_abs_sinc_rpow_Ioi_le (hp : 1 < p) :
    (∫ t in Ioi π, |sinc t| ^ p) ≤ π ^ (-(p-1)) / (p-1) := by
  have h : -p < -1 := by linarith
  refine (setIntegral_mono_on (integrableOn_abs_sinc_rpow_Ioi hp)
    (integrableOn_Ioi_rpow_of_lt h pi_pos) measurableSet_Ioi
    (fun t ht => sinc_rpow_le (pi_pos.trans ht) (by linarith : 0 ≤ p))).trans_eq ?_
  rw [integral_Ioi_rpow_of_lt h pi_pos, show -p + 1 = -(p - 1) by ring, neg_div_neg_eq]

private lemma one_lt_recip (hρ : 0 < ρ) (hsmall : ρ ≤ 0.02) :
    1 < 1 / ρ := by
  rw [lt_div_iff₀ hρ]
  linarith

theorem integrable_sinc (hρ : 0 < ρ) (hsmall : ρ ≤ 0.02) :
    Integrable (fun t : ℝ => |sinc t| ^ (1 / ρ)) :=
  integrable_abs_sinc_rpow (one_lt_recip hρ hsmall)

/-- Retain the sixth term of the exponential series at p - 1. -/
private lemma tail_power_le {x : ℝ} (hx : 0 < x) :
    π ^ (-x) / x ≤ 720 * (x⁻¹)^7 := by
  have hlog : 1 ≤ log π :=
    (Real.le_log_iff_exp_le pi_pos).2 (exp_one_lt_three.trans pi_gt_three).le
  have h : x ^ 6 / 720 ≤ exp (log π * x) := by
    have ht := Real.pow_div_factorial_le_exp x hx.le 6
    norm_num [Nat.factorial] at ht
    exact ht.trans (exp_le_exp.mpr (le_mul_of_one_le_left hx.le hlog))
  rw [Real.rpow_neg pi_pos.le, Real.rpow_def_of_pos pi_pos]
  calc
    _ ≤ (x ^ 6 / 720)⁻¹ / x :=
      div_le_div_of_nonneg_right (inv_anti₀ (by positivity) h) hx.le
    _ = _ := by field_simp

/-- Both tails together, before normalization. -/
theorem sinc_tail_le (hρ : 0 < ρ) (hsmall : ρ ≤ 0.02) :
    2 * (∫ t in Ioi π, |sinc t| ^ (1 / ρ)) ≤
      √(6 * π * ρ) * (0.00075 * ρ ^ 2) := by
  have hp := one_lt_recip hρ hsmall
  have hx : 0 < 1 / ρ - 1 := sub_pos.mpr hp
  have hi : (1 / ρ - 1)⁻¹ ≤ 10 / 9 * ρ := by
    rw [inv_le_iff_one_le_mul₀ hx]
    field_simp
    linarith
  have hroot : ρ ≤ √(6 * π * ρ) := by
    rw [Real.le_sqrt hρ.le (by positivity), sq]
    exact mul_le_mul_of_nonneg_right (by linarith [pi_gt_three]) hρ.le
  calc
    _ ≤ 2 * (720 * ((1 / ρ - 1)⁻¹)^7) :=
      mul_le_mul_of_nonneg_left
        ((integral_abs_sinc_rpow_Ioi_le hp).trans (tail_power_le hx)) (by norm_num)
    _ ≤ 2 * (720 * (10 / 9 * ρ)^7) := by gcongr
    _ = (1440 * (10/9)^7 * ρ^4) * ρ^3 := by ring
    _ ≤ (1440 * (10/9)^7 * (0.02:ℝ)^4) * ρ^3 := by gcongr
    _ ≤ 0.00075 * ρ^3 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = ρ * (0.00075 * ρ^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hroot (by positivity)

/-- Polynomial times the Gaussian with variance 3ρ. -/
def gaussianTerm (ρ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  t ^ n * exp (-(1 / (6 * ρ)) * t ^ 2)

theorem integrable_gaussianTerm (hρ : 0 < ρ) (n : ℕ) :
    Integrable (gaussianTerm ρ n) := by
  have hn : (-1 : ℝ) < (n : ℝ) := by linarith [(Nat.cast_nonneg (α := ℝ) n)]
  unfold gaussianTerm
  simpa only [Real.rpow_natCast] using
    (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / (6 * ρ)) (by positivity) hn)

theorem integral_gaussianTerm_zero (ρ : ℝ) :
    (∫ t, gaussianTerm ρ 0 t) = √(6 * π * ρ) := by
  simp only [gaussianTerm, pow_zero, one_mul, integral_gaussian]
  rw [one_div, div_inv_eq_mul]
  ring_nf

/-- Integrate the derivative of 3ρ times the (n+1)st term on the whole line. -/
theorem integral_gaussianTerm_step (hρ : 0 < ρ) (n : ℕ) :
    (∫ t, gaussianTerm ρ (n + 2) t) =
      (3 * ρ * (n + 1 : ℝ)) * ∫ t, gaussianTerm ρ n t := by
  have hd (t : ℝ) :
      HasDerivAt (fun x => (3 * ρ) * gaussianTerm ρ (n + 1) x)
        (3 * ρ * (n + 1 : ℝ) * gaussianTerm ρ n t - gaussianTerm ρ (n + 2) t) t := by
    have he := (((hasDerivAt_id t).pow 2).const_mul (-(1 / (6 * ρ)))).exp
    convert ((((hasDerivAt_id t).pow (n + 1)).mul he).const_mul (3 * ρ)) using 1
    · rfl
    simp [gaussianTerm]
    field_simp
    ring
  have hi := (integrable_gaussianTerm hρ n).const_mul (3 * ρ * (n + 1 : ℝ))
  have hj := integrable_gaussianTerm hρ (n + 2)
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd (hi.sub hj)
    ((integrable_gaussianTerm hρ (n + 1)).const_mul (3 * ρ))
  rw [integral_sub hi hj, integral_const_mul] at h
  exact (sub_eq_zero.mp h).symm

theorem integral_gaussianTerm_four (hρ : 0 < ρ) :
    (∫ t, gaussianTerm ρ 4 t) = 27 * ρ^2 * √(6 * π * ρ) := by
  rw [integral_gaussianTerm_step hρ 2, integral_gaussianTerm_step hρ 0,
    integral_gaussianTerm_zero]
  norm_num
  ring

theorem integral_gaussianTerm_eight (hρ : 0 < ρ) :
    (∫ t, gaussianTerm ρ 8 t) = 8505 * ρ^4 * √(6 * π * ρ) := by
  rw [integral_gaussianTerm_step hρ 6, integral_gaussianTerm_step hρ 4,
    integral_gaussianTerm_four hρ]
  norm_num
  ring

/-- A global quadratic upper bound for the negative exponential. -/
theorem exp_neg_le_quadratic {u : ℝ} (hu : 0 ≤ u) :
    exp (-u) ≤ 1 - u + u^2 / 2 := by
  let f : ℝ → ℝ := fun x => 1 - x + x^2 / 2 - exp (-x)
  have hd (x : ℝ) : HasDerivAt f (-1 + x + exp (-x)) x := by
    convert (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
      (((hasDerivAt_id x).pow 2).div_const 2)).sub (hasDerivAt_id x).neg.exp using 1
    · rfl
    · simp
  have hm : MonotoneOn f (Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hd x).deriv]
      linarith [Real.add_one_le_exp (-x)]
  have h := hm ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  simpa [f] using h

theorem abs_sinc_le_gaussian_quartic {t : ℝ} (ht : |t| < π) :
    |sinc t| ≤ exp (-t^2 / 6 - t^4 / 180) := by
  by_cases hz : t = 0
  · simp [hz]
  have he : sinc |t| = sinc t := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, sinc_neg]
  have h := Sinc.sinc_gaussian_quartic _ (abs_pos.mpr hz) ht
  rw [← sinc_of_ne_zero (abs_pos.mpr hz).ne', he, sq_abs,
    show |t|^4 = t^4 by rw [show (4:ℕ) = 2 * 2 by decide, pow_mul, sq_abs, pow_mul]] at h
  rwa [abs_of_pos (sinc_pos ht)]

/-- Taylor majorant on the central interval, extended to the whole line. -/
def majorant (ρ t : ℝ) : ℝ :=
  gaussianTerm ρ 0 t - (1 / (180 * ρ)) * gaussianTerm ρ 4 t +
    (1 / (2 * (180 * ρ)^2)) * gaussianTerm ρ 8 t

theorem majorant_eq (ρ t : ℝ) :
    majorant ρ t = exp (-(1 / (6 * ρ)) * t^2) *
      (1 - t^4 / (180 * ρ) + (t^4 / (180 * ρ))^2 / 2) := by
  unfold majorant gaussianTerm
  ring

theorem majorant_nonneg (ρ t : ℝ) : 0 ≤ majorant ρ t := by
  rw [majorant_eq]
  apply mul_nonneg (exp_pos _).le
  nlinarith only [sq_nonneg (t^4 / (180 * ρ) - 1)]

theorem sinc_le_majorant (hρ : 0 < ρ) {t : ℝ} (ht : |t| < π) :
    |sinc t| ^ (1 / ρ) ≤ majorant ρ t := by
  rw [majorant_eq]
  calc
    _ ≤ exp (-t^2 / 6 - t^4 / 180) ^ (1 / ρ) :=
      Real.rpow_le_rpow (abs_nonneg _) (abs_sinc_le_gaussian_quartic ht) (by positivity)
    _ = exp (-(1 / (6 * ρ)) * t^2) * exp (-(t^4 / (180 * ρ))) := by
      rw [← Real.exp_mul, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_neg_le_quadratic (by positivity)) (exp_pos _).le

theorem integrable_majorant (hρ : 0 < ρ) : Integrable (majorant ρ) := by
  unfold majorant
  exact ((integrable_gaussianTerm hρ 0).sub
    ((integrable_gaussianTerm hρ 4).const_mul _)).add
      ((integrable_gaussianTerm hρ 8).const_mul _)

theorem integral_majorant (hρ : 0 < ρ) :
    (∫ t, majorant ρ t) = √(6 * π * ρ) * (1 - 0.15 * ρ + 0.13125 * ρ^2) := by
  have h0 := integrable_gaussianTerm hρ 0
  have h4 := (integrable_gaussianTerm hρ 4).const_mul (1 / (180 * ρ))
  have h8 := (integrable_gaussianTerm hρ 8).const_mul (1 / (2 * (180 * ρ)^2))
  have h04 : Integrable (fun t => gaussianTerm ρ 0 t -
      (1 / (180 * ρ)) * gaussianTerm ρ 4 t) := h0.sub h4
  unfold majorant
  rw [integral_add h04 h8, integral_sub h0 h4, integral_const_mul,
    integral_const_mul, integral_gaussianTerm_zero, integral_gaussianTerm_four hρ,
    integral_gaussianTerm_eight hρ]
  field_simp
  ring

/-- Central estimate, valid for all positive ρ. -/
theorem sinc_central_le (hρ : 0 < ρ) :
    (∫ t in Ioo (-π) π, |sinc t| ^ (1 / ρ)) ≤
      √(6 * π * ρ) * (1 - 0.15 * ρ + 0.13125 * ρ^2) := by
  have hi := integrable_majorant hρ
  have hc := continuous_abs_sinc_rpow (by positivity : 0 < 1 / ρ)
  calc
    _ ≤ ∫ t in Ioo (-π) π, majorant ρ t :=
      setIntegral_mono_on (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        hi.integrableOn measurableSet_Ioo (fun _ ht => sinc_le_majorant hρ (abs_lt.mpr ht))
    _ ≤ ∫ t, majorant ρ t := setIntegral_le_integral hi (ae_of_all _ (majorant_nonneg ρ))
    _ = _ := integral_majorant hρ

/-- The scalar factor in the geometric Brascamp–Lieb product of §2. -/
theorem sinc_integral_le (hρ : 0 < ρ) (hsmall : ρ ≤ 0.02) :
    (√(6 * π * ρ))⁻¹ * (∫ t : ℝ, |sinc t| ^ (1 / ρ)) ≤
      1 - 0.15 * ρ + 0.132 * ρ^2 := by
  rw [inv_mul_le_iff₀ (by positivity : 0 < √(6 * π * ρ)),
    integral_abs_sinc_rpow_split (one_lt_recip hρ hsmall)]
  exact (add_le_add (sinc_central_le hρ) (sinc_tail_le hρ hsmall)).trans_eq (by ring)

/-- Dimension-free form of the scalar upper estimate in Proposition 2.1. -/
theorem exists_sinc_integral_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 0.02 →
      (√(6 * π * ρ))⁻¹ * (∫ t : ℝ, |sinc t| ^ (1 / ρ)) ≤
        1 - 0.15 * ρ + C * ρ^2 :=
  ⟨0.132, by norm_num, fun _ hρ hsmall => sinc_integral_le hρ hsmall⟩

/-- The rescaled test function for a unit direction in geometric BL. -/
theorem integrable_scaled_sinc (hρ : 0 < ρ) (hsmall : ρ ≤ 0.02) :
    Integrable (fun t : ℝ => |sinc (√ρ * t)| ^ (1 / ρ)) :=
  (integrable_sinc hρ hsmall).comp_mul_left' (Real.sqrt_pos.mpr hρ).ne'

theorem scaled_sinc_integral_eq (ρ : ℝ) :
    (√(6 * π))⁻¹ * (∫ t : ℝ, |sinc (√ρ * t)| ^ (1 / ρ)) =
      (√(6 * π * ρ))⁻¹ * (∫ t : ℝ, |sinc t| ^ (1 / ρ)) := by
  rw [Measure.integral_comp_mul_left (fun t : ℝ => |sinc t| ^ (1 / ρ)) (√ρ),
    smul_eq_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg ρ)),
    Real.sqrt_mul (by positivity : 0 ≤ 6 * π), mul_inv, mul_assoc]

theorem normalized_sinc_nonneg (ρ : ℝ) :
    0 ≤ (√(6 * π * ρ))⁻¹ * (∫ t : ℝ, |sinc t| ^ (1 / ρ)) :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)

/-- A zero column contributes the factor 1, with no integrability claim at ρ = 0. -/
theorem sinc_factor_le_exp (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 0.02) :
    ((√(6 * π * ρ))⁻¹ * (∫ t : ℝ, |sinc t| ^ (1 / ρ))) ^ ρ ≤
      exp (-0.15 * ρ^2 + 0.132 * ρ^3) := by
  rcases hρ.eq_or_lt with rfl | hp
  · simp
  have h := (sinc_integral_le hp hsmall).trans
    (show 1 - 0.15 * ρ + 0.132 * ρ^2 ≤ exp (-0.15 * ρ + 0.132 * ρ^2) by
      linarith only [Real.add_one_le_exp (-0.15 * ρ + 0.132 * ρ^2)])
  refine (Real.rpow_le_rpow (normalized_sinc_nonneg ρ) h hp.le).trans_eq ?_
  rw [← Real.exp_mul]
  congr 1
  ring

/-- The product of scalar factors after geometric BL, allowing zero columns. -/
theorem sinc_product_le_exp {N k : ℕ} (S : Section N k) (hm : S.m ≤ 0.02) :
    (∏ i, ((√(6 * π * S.ρ i))⁻¹ * (∫ t : ℝ, |sinc t| ^ (1 / S.ρ i))) ^ (S.ρ i)) ≤
      exp (-0.15 * S.δ + 0.132 * ∑ i, S.ρ i ^ 3) := by
  rw [Section.δ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀
    (fun i _ => Real.rpow_nonneg (normalized_sinc_nonneg (S.ρ i)) _)
    (fun i _ => sinc_factor_le_exp (S.ρ_nonneg i) ((S.ρ_le_m i).trans hm))

end CubeSections.SincIntegral

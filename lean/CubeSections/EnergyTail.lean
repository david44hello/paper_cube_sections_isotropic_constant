-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
public import CubeSections.FirstBL

@[expose] public section
noncomputable section

namespace CubeSections.EnergyTail

open Real MeasureTheory Set

/-- The derivative of the difference is nonnegative by the tangent line to exp at zero. -/
theorem two_sub_le_mul_exp_neg {s : ℝ} (hs : 0 ≤ s) :
    2 - s ≤ (2 + s) * exp (-s) := by
  let f (x : ℝ) := (2 + x) * exp (-x) - (2 - x)
  have hd (x : ℝ) : HasDerivAt f (1 - (1 + x) * exp (-x)) x := by
    have h := hasDerivAt_id' x
    convert ((h.const_add 2).mul h.neg.exp).sub (h.const_sub 2) using 1
    simp only [Pi.neg_apply]
    ring
  have hm : Monotone f := by
    refine monotone_of_hasDerivAt_nonneg hd fun x => ?_
    change 0 ≤ 1 - (1 + x) * exp (-x)
    rw [sub_nonneg, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos x), one_mul, add_comm]
    exact add_one_le_exp x
  have h0 : f 0 = 0 := by simp [f]
  exact sub_nonneg.mp (h0 ▸ hm hs : 0 ≤ f s)

/-- The exact integral for the affine lower bound on B. -/
theorem integral_exp_affine {s : ℝ} (hs : s ≠ 0) :
    (∫ u in (0:ℝ)..1, exp (s * u + -s)) = (1 - exp (-s)) / s := by
  rw [intervalIntegral.integral_comp_mul_add Real.exp hs, integral_exp, mul_one,
    add_neg_cancel, exp_zero, mul_zero, zero_add, smul_eq_mul, div_eq_inv_mul]

theorem integral_exp_affine_le {s : ℝ} (hs : 0 ≤ s) :
    (∫ u in (0:ℝ)..1, exp (s * u + -s)) ≤ (1 + s / 2)⁻¹ := by
  rcases hs.eq_or_lt with h | h
  · subst s
    simp
  rw [integral_exp_affine h.ne', div_le_iff₀ h, ← one_div, div_mul_eq_mul_div,
    one_mul, le_div_iff₀ (by positivity : 0 < 1 + s / 2)]
  linarith [two_sub_le_mul_exp_neg h.le]

/-- Equation (energy-tail) of §4, including the zero-parameter case. -/
theorem F_le {c β α : ℝ} (hc : 0 < c) (ha : 0 ≤ α)
    (hβ : α ≤ β - 1/(8*c)) (t : ℝ) :
    FirstBL.F c β t ≤ (1 + α*t^2/(2*c))⁻¹ := by
  let s := α*t^2/c
  have hs : 0 ≤ s := by unfold s; positivity
  have he : α*t^2/(2*c) = s/2 := by unfold s; ring
  rw [he]
  refine le_trans ?_ (integral_exp_affine_le hs)
  apply intervalIntegral.integral_mono_on zero_le_one
    ((FirstBL.density_continuous c β t).intervalIntegrable _ _)
    ((show Continuous (fun u : ℝ => exp (s*u + -s)) by fun_prop).intervalIntegrable _ _)
  intro u hu
  rw [FirstBL.density, exp_le_exp]
  calc
    _ ≤ -t^2 * (α * (1-u)) / c :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left
        (FirstBL.B_lower hc ha hβ hu) (neg_nonpos.mpr (sq_nonneg _))) hc.le
    _ = _ := by unfold s; ring

/-- Bernoulli at exponent p / q fixes the tail exponent at any q in (0,p]. -/
theorem bernoulli_tail {x p q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) (hp : q ≤ p) :
    ((1 + x / p)⁻¹) ^ p ≤ (1 + x / q) ^ (-q) := by
  have hp' := hq.trans_le hp
  have hb := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ x / p from (by norm_num : (-1:ℝ) ≤ 0).trans (by positivity))
    ((one_le_div hq).mpr hp)
  rw [show p / q * (x / p) = x / q by field_simp] at hb
  have h := Real.rpow_le_rpow (by positivity) hb hq.le
  rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hq.ne'] at h
  rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  exact inv_anti₀ (by positivity) h

/-- The scaled factor of the second application of BL, with p = c / ρ. -/
theorem scaled_le {c β α ρ q : ℝ} (hc : 0 < c) (ha : 0 ≤ α)
    (hβ : α ≤ β - 1/(8*c)) (hρ : 0 < ρ) (hq : 0 < q) (hp : q ≤ c/ρ) (z : ℝ) :
    FirstBL.F c β (√ρ * z) ^ (c/ρ) ≤ (1 + (α/2)*z^2/q) ^ (-q) := by
  refine le_trans ?_ (bernoulli_tail (x := (α/2)*z^2) (by positivity) hq hp)
  apply Real.rpow_le_rpow (FirstBL.F_nonneg _ _ _) _ (by positivity)
  rw [show (α/2)*z^2/(c/ρ) = α*(√ρ*z)^2/(2*c) by
    rw [mul_pow, Real.sq_sqrt hρ.le]
    field_simp]
  exact F_le hc ha hβ _

variable {ρ : ℝ}

/-- The exterior estimate in §4 is valid on the whole line. -/
theorem exterior (hρ : 0 < ρ) (hm : ρ ≤ 0.006) (z : ℝ) :
    FirstBL.F (1-ρ) 0.15 (√ρ*z) ^ ((1-ρ)/ρ) ≤ (1 + 0.012*z^2/165) ^ (-165 : ℤ) := by
  have hc : 0 < 1-ρ := by linarith
  have hβ : (0.024 : ℝ) ≤ 0.15 - 1/(8*(1-ρ)) := by
    rw [le_sub_comm, div_le_iff₀ (by positivity : 0 < 8*(1-ρ))]
    linarith
  have hp : 165 ≤ (1-ρ)/ρ := (le_div_iff₀ hρ).mpr (by linarith)
  rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_ofNat,
    show (0.012 : ℝ) = 0.024/2 by norm_num]
  exact scaled_le hc (by norm_num) hβ hρ (by norm_num) hp z

/-- The Cauchy bound when β = 1/2, α = 1/4. -/
theorem coarse (hρ : 0 < ρ) (hm : ρ ≤ 1/2) (z : ℝ) :
    FirstBL.F (1-ρ) 0.5 (√ρ*z) ^ ((1-ρ)/ρ) ≤ (1 + z^2/8)⁻¹ := by
  have hc : 0 < 1-ρ := by linarith
  have hβ : (1:ℝ)/4 ≤ 0.5 - 1/(8*(1-ρ)) := by
    rw [le_sub_comm, div_le_iff₀ (by positivity : 0 < 8*(1-ρ))]
    linarith
  have hp : 1 ≤ (1-ρ)/ρ := (one_le_div hρ).mpr (by linarith)
  refine (scaled_le hc (by norm_num) hβ hρ zero_lt_one hp z).trans_eq ?_
  rw [Real.rpow_neg (by positivity), Real.rpow_one]
  ring

private theorem coarse_scaled (hρ : 0 < ρ) (hm : ρ ≤ 1/2) (z : ℝ) :
    FirstBL.F (1-ρ) 0.5 (√ρ*z) ^ ((1-ρ)/ρ) ≤ (1 + ((√8)⁻¹*z)^2)⁻¹ := by
  rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8), ← div_eq_inv_mul]
  exact coarse hρ hm z

theorem integrable_coarse (hρ : 0 < ρ) (hm : ρ ≤ 1/2) :
    Integrable (fun z : ℝ => FirstBL.F (1-ρ) 0.5 (√ρ*z) ^ ((1-ρ)/ρ)) := by
  apply (integrable_inv_one_add_mul_sq (by positivity : (√8 : ℝ)⁻¹ ≠ 0)).mono'
  · exact (((FirstBL.F_measurable _ _).comp
      (measurable_const.mul measurable_id)).pow_const _).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (FirstBL.F_nonneg _ _ _) _)]
  exact coarse_scaled hρ hm z

/-- The uniform bound J* = π √8 in §4. -/
theorem J_le (hρ : 0 < ρ) (hm : ρ ≤ 1/2) :
    (∫ z : ℝ, FirstBL.F (1-ρ) 0.5 (√ρ*z) ^ ((1-ρ)/ρ)) ≤ π * √8 := by
  refine (integral_mono (integrable_coarse hρ hm)
    (integrable_inv_one_add_mul_sq (by positivity : (√8 : ℝ)⁻¹ ≠ 0))
    (coarse_scaled hρ hm)).trans_eq ?_
  rw [integral_univ_inv_one_add_mul_sq, abs_of_pos (by positivity : 0 < (√8 : ℝ)⁻¹),
    div_inv_eq_mul]

end CubeSections.EnergyTail

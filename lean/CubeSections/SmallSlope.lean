-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Heat
@[expose] public section
noncomputable section
namespace CubeSections
open MeasureTheory Real Set

/-- Monotonicity of the quadratic remainder of the exponential divided by x². -/
lemma exp_remainder {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    exp x ≤ 1 + x + 0.72*x^2 := by
  let g (t : ℝ) := (t-2)*exp t + t + 2
  have hg (t : ℝ) : HasDerivAt g ((t-1)*exp t+1) t := by
    unfold g
    convert ((((hasDerivAt_id' t).sub_const 2).mul (Real.hasDerivAt_exp t)).add
      (hasDerivAt_id' t)).add_const 2 using 1
    ring
  have gm : Monotone g := monotone_of_deriv_nonneg (fun t => (hg t).differentiableAt) (by
    intro t
    rw [(hg t).deriv]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith)
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  let f (t : ℝ) := (exp t - 1 - t)/t^2
  have hf (t : ℝ) (ht : 0 < t) : HasDerivAt f (g t/t^3) t := by
    unfold f g
    convert (((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id' t)).div
      ((hasDerivAt_id' t).pow 2) (show t^2 ≠ 0 by positivity) using 1
    simp only [Pi.pow_apply, Pi.sub_apply]
    field_simp
    ring
  have hm : MonotoneOn f (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 < t := interior_subset ht
      rw [(hf t ht').deriv]
      exact div_nonneg ((show g 0 = 0 by norm_num [g]) ▸ gm ht'.le : 0 ≤ g t) (by positivity)
  have he := hm h zero_lt_one hx'
  simp only [f, one_pow, div_one] at he
  have ht := (div_le_iff₀ (by positivity : 0 < x^2)).mp he
  linarith only [ht, mul_le_mul_of_nonneg_right
    (show exp 1 ≤ 2.72 by linarith [Real.exp_one_lt_d9]) (sq_nonneg x)]

lemma integral_quadratic_profile (j q : ℝ) :
    (∫ u in (0:ℝ)..1, j*u^2*(1 + (1-u^2)*q/2 + 0.72*((1-u^2)*q/2)^2)) =
      j*(1/3 + q/15 + 1.44*q^2/105) := by
  let a := j*(1 + q/2 + 0.18*q^2)
  let b := -j*(q/2+0.36*q^2)
  let c := 0.18*j*q^2
  have hf : (fun u : ℝ => j*u^2*(1 + (1-u^2)*q/2 + 0.72*((1-u^2)*q/2)^2)) =
      (fun u : ℝ => a*u^2 + b*u^4 + c*u^6) := by
    funext u
    unfold a b c
    ring
  have hi (r : ℝ) (n : ℕ) : IntervalIntegrable (fun u => r*u^n) volume (0:ℝ) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hf, intervalIntegral.integral_add ((hi a 2).add (hi b 4)) (hi c 6),
    intervalIntegral.integral_add (hi a 2) (hi b 4)]
  simp only [intervalIntegral.integral_const_mul]
  norm_num [integral_pow, a, b, c]
  ring

namespace Profiles
variable {N k : ℕ} {S : Section N k} {s J : ℝ} {g : Fin N → ℝ → ℝ}
variable (h : Profiles S s J g)
include h

lemma small_deficit (hm : S.m ≤ 0.006) (hs : 0.006/2 < s) (i : Fin N) :
    1 - g i 1 ≤ edge (g i) * (1/3 + (0.006/s)/15 + 1.44*(0.006/s)^2/105) := by
  have hs' : 0 < s := by linarith
  have hq : 0.006/s ≤ 2 := (div_le_iff₀ hs').mpr (by linarith)
  rw [← slope_integral (h.smooth i) (h.norm i), ← integral_quadratic_profile]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((slope_weight_cont (h.smooth i)).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  intro u hu
  have h₁ : 0 ≤ 1-u^2 := by nlinarith [hu.1, hu.2]
  refine (slope_weight_le (h.slope i) u hu).trans
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (h.bounds i).1 (sq_nonneg _)))
  have hρ := div_le_div_of_nonneg_right ((S.ρ_le_m i).trans hm) hs'.le
  refine (exp_le_exp.mpr (show (1-u^2)*(S.ρ i/s)/2 ≤ (1-u^2)*(0.006/s)/2 by gcongr)).trans
    (exp_remainder (by positivity) ?_)
  nlinarith [mul_le_mul_of_nonneg_left hq h₁, sq_nonneg u]

lemma small_heat (hm : S.m ≤ 0.006) (hs : 0.006/2 < s) :
    (k:ℝ)/(s+1/3) - k/(1+3*s)^2 * (0.6*0.006/s + 0.124*0.006^2/s^2) ≤ J := by
  have ha : 0 < s := by linarith
  have hk := S.k_pos
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.small_deficit hm hs i)
  rw [h.sum_deficit, ← Finset.sum_mul, h.sum_edge] at hb
  let σ := s + 1/3
  let b := (0.006/s)/15 + 1.44*(0.006/s)^2/105
  have hσ : 0 < σ := by unfold σ; positivity
  have hp : 0 ≤ b := by unfold b; positivity
  have hj : (k:ℝ)/(σ+b) ≤ J := by
    rw [div_le_iff₀ (by positivity)]
    unfold σ b
    linarith
  refine le_trans ?_ hj
  have he : 9*b ≤ 0.6*0.006/s + 0.124*0.006^2/s^2 := by
    unfold b
    field_simp
    linarith
  have hd : (1+3*s)^2 = 9*σ^2 := by unfold σ; ring
  rw [hd]
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left he (by positivity)) _) ?_
  change (k:ℝ)/σ - _ ≤ _
  field_simp
  nlinarith [mul_nonneg (sq_nonneg b) hk.le]

end Profiles

theorem Section.volume_lower_small {N k : ℕ} (S : Section N k) (hm : S.m ≤ 0.006)
    (g : ℝ → Fin N → ℝ → ℝ) (h : ∀ s, 0 < s → Profiles S s (S.heatJ s) (g s)) :
    -0.024 * k < S.logVol - k * log (6/π) := by
  rw [← show S.heatH 0 = S.logVol - k * log (6/π) by simp [Section.heatH]]
  exact HeatIntegral.heat_lower_small_of_deriv S.k_pos S.heatH_zero
    (fun _ hs => S.heatH_deriv hs) S.heatH_infty (fun s hs => (h s hs.1).nonneg)
    (fun s hs => (h s (by linarith)).small_heat hm hs)

end CubeSections

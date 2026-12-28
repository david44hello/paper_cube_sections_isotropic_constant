-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Inputs.Published
@[expose] public section
noncomputable section
open Real MeasureTheory
open scoped InnerProductSpace
namespace CubeSections.BL

open Filter

/-- Approximate a nonnegative integrable function by strictly positive continuous
integrable functions, with almost everywhere convergence and convergence of integrals. -/
theorem approx (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ f t) (hm : Measurable f) (hi : Integrable f) :
    ∃ g : ℕ → ℝ → ℝ, (∀ n t, 0 < g n t) ∧ (∀ n, Continuous (g n)) ∧
      (∀ n, Integrable (g n)) ∧
      (∀ᵐ t : ℝ, Tendsto (fun n => g n t) atTop (nhds (f t))) ∧
      Tendsto (fun n => ∫ t, g n t) atTop (nhds (∫ t, f t)) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have hlim : Tendsto ε atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u _ hu huc hui using fun n =>
    hi.exists_hasCompactSupport_lintegral_sub_le (ENNReal.ofReal_pos.mpr (hε n)).ne'
  -- Taking absolute values cannot increase the distance to a nonnegative target.
  let a (n : ℕ) (t : ℝ) := |u n t|
  have hai (n : ℕ) : Integrable (a n) := (hui n).abs
  have hL : Tendsto (fun n => ∫⁻ t, ‖a n t - f t‖ₑ) atTop (nhds 0) := by
    have hε' := ENNReal.tendsto_ofReal hlim
    rw [ENNReal.ofReal_zero] at hε'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε'
      (fun _ => zero_le) fun n => le_trans ?_ (hu n)
    refine lintegral_mono fun t => eNorm_le_iff_norm_le.mpr ?_
    rw [norm_sub_rev]
    simpa only [abs_of_nonneg (hf t), a] using norm_abs_sub_abs (f t) (u n t)
  have hI : Tendsto (fun n => ∫ t, a n t) atTop (nhds (∫ t, f t)) :=
    tendsto_integral_of_L1 f hm.aestronglyMeasurable (Eventually.of_forall hai) hL
  have hM : TendstoInMeasure volume a atTop f := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
    apply hL.congr
    intro n
    exact (eLpNorm_one_eq_lintegral_eNorm ((hai n).sub hi).aestronglyMeasurable).symm
  obtain ⟨k, hk, hae⟩ := hM.exists_seq_tendsto_ae
  -- A vanishing multiple of the Gaussian gives strict positivity everywhere.
  let φ (t : ℝ) := exp (-1 * t ^ 2)
  have hφ : Integrable φ := integrable_exp_neg_mul_sq zero_lt_one
  have hc : Continuous φ := by unfold φ; fun_prop
  refine ⟨fun n t => a (k n) t + ε n * φ t, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun n t => add_pos_of_nonneg_of_pos (abs_nonneg _) (mul_pos (hε n) (exp_pos _))
  · exact fun n => (huc (k n)).abs.add (continuous_const.mul hc)
  · exact fun n => (hai (k n)).add (hφ.const_mul (ε n))
  · filter_upwards [hae] with t ht
    simpa only [zero_mul, add_zero] using ht.add (hlim.mul_const (φ t))
  · simp_rw [integral_add (hai (k _)) (hφ.const_mul _), integral_const_mul]
    simpa only [Function.comp_def, zero_mul, add_zero] using
      (hI.comp hk.tendsto_atTop).add (hlim.mul_const (∫ t, φ t))

end CubeSections.BL

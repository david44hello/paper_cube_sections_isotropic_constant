-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Analysis
@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology
namespace CubeSections.Sinc

private lemma compare_at_zero
    (g dg : ℝ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hc : ContinuousOn g (Icc 0 b))
    (hd : ∀ t ∈ Ioo 0 b, HasDerivAt g (dg t) t)
    (hp : ∀ t ∈ Ioo 0 b, 0 ≤ dg t) :
    g 0 ≤ g b := by
  have hm : MonotoneOn g (Icc 0 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) b) hc
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd t ht).deriv]
      exact hp t ht
  exact hm ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb

private lemma sin_sub_mul_cos_nonneg
    {x : ℝ} (hx : 0 ≤ x) (hxπ : x ≤ π) :
    0 ≤ Real.sin x - x * Real.cos x := by
  have h := compare_at_zero
    (g := fun t : ℝ => Real.sin t - t * Real.cos t)
    (dg := fun t : ℝ => t * Real.sin t)
    hx
    (by fun_prop)
    (by
      intro t ht
      convert
        (Real.hasDerivAt_sin t).sub
          ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t)) using 1 <;>
        first | rfl | (dsimp; ring))
    (by
      intro t ht
      exact mul_nonneg ht.1.le
        (Real.sin_pos_of_pos_of_lt_pi ht.1
          (lt_of_lt_of_le ht.2 hxπ)).le)
  simpa using h

private lemma second_trig_nonneg
    {x : ℝ} (hx : 0 ≤ x) (hxπ : x ≤ π) :
    0 ≤ (15 - 4 * x ^ 2) * Real.sin x -
      (15 * x + x ^ 3) * Real.cos x := by
  have h := compare_at_zero
    (g := fun t : ℝ =>
      (15 - 4 * t ^ 2) * Real.sin t -
        (15 * t + t ^ 3) * Real.cos t)
    (dg := fun t : ℝ =>
      7 * t * (Real.sin t - t * Real.cos t) +
        t ^ 3 * Real.sin t)
    hx
    (by fun_prop)
    (by
      intro t ht
      have h₁ :=
        ((hasDerivAt_const t (15 : ℝ)).sub
          (((hasDerivAt_id t).pow 2).const_mul 4)).mul
          (Real.hasDerivAt_sin t)
      have h₂ :=
        (((hasDerivAt_id t).const_mul 15).add
          ((hasDerivAt_id t).pow 3)).mul
          (Real.hasDerivAt_cos t)
      convert h₁.sub h₂ using 1 <;>
        first | rfl | (dsimp; ring))
    (by
      intro t ht
      have hs : 0 ≤ Real.sin t :=
        (Real.sin_pos_of_pos_of_lt_pi ht.1
          (lt_of_lt_of_le ht.2 hxπ)).le
      have hh : 0 ≤ Real.sin t - t * Real.cos t :=
        sin_sub_mul_cos_nonneg ht.1.le (le_trans ht.2.le hxπ)
      exact add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) ht.1.le) hh)
        (mul_nonneg (pow_nonneg ht.1.le 3) hs))
  simpa using h

private lemma quartic_trig_nonneg
    {x : ℝ} (hx : 0 ≤ x) (hxπ : x ≤ π) :
    0 ≤ (1 - x ^ 2 / 3 - x ^ 4 / 45) * Real.sin x -
      x * Real.cos x := by
  have h := compare_at_zero
    (g := fun t : ℝ =>
      (1 - t ^ 2 / 3 - t ^ 4 / 45) * Real.sin t -
        t * Real.cos t)
    (dg := fun t : ℝ =>
      t / 45 *
        ((15 - 4 * t ^ 2) * Real.sin t -
          (15 * t + t ^ 3) * Real.cos t))
    hx
    (by fun_prop)
    (by
      intro t ht
      have hp :=
        ((hasDerivAt_const t (1 : ℝ)).sub
          (((hasDerivAt_id t).pow 2).div_const 3)).sub
          (((hasDerivAt_id t).pow 4).div_const 45)
      convert
        (hp.mul (Real.hasDerivAt_sin t)).sub
          ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t)) using 1 <;>
        first | rfl | (dsimp; ring))
    (by
      intro t ht
      exact mul_nonneg
        (div_nonneg ht.1.le (by norm_num))
        (second_trig_nonneg ht.1.le (le_trans ht.2.le hxπ)))
  simpa using h

private lemma hasDerivAt_weighted_sinc_complement
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ =>
        1 - Real.sinc s * Real.exp (s ^ 2 / 6 + s ^ 4 / 180))
      (Real.exp (t ^ 2 / 6 + t ^ 4 / 180) / t ^ 2 *
        ((1 - t ^ 2 / 3 - t ^ 4 / 45) * Real.sin t -
          t * Real.cos t))
      t := by
  have hs :
      HasDerivAt Real.sinc
        ((Real.cos t * t - Real.sin t) / t ^ 2) t := by
    have hquot :
        HasDerivAt (fun s : ℝ => Real.sin s / s)
          ((Real.cos t * t - Real.sin t) / t ^ 2) t := by
      convert
        (Real.hasDerivAt_sin t).div (hasDerivAt_id t) ht.ne' using 1 <;>
        first | rfl | (dsimp; ring)
    apply hquot.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    simp only [Real.sinc_of_ne_zero (ne_of_gt hs)]
  have hq :
      HasDerivAt (fun s : ℝ => s ^ 2 / 6 + s ^ 4 / 180)
        (t / 3 + t ^ 3 / 45) t := by
    convert
      (((hasDerivAt_id t).pow 2).div_const 6).add
        (((hasDerivAt_id t).pow 4).div_const 180) using 1 <;>
      first | rfl | (dsimp; ring)
  convert
    (hasDerivAt_const t (1 : ℝ)).sub (hs.mul hq.exp) using 1
  simp only [Real.sinc_of_ne_zero ht.ne']
  field_simp [ht.ne']
  ring

theorem sinc_gaussian_quartic (x : ℝ) (hx : 0 < x) (hxπ : x < π) :
    Real.sin x / x ≤ Real.exp (-x^2 / 6 - x^4 / 180) := by
  have hqcont :
      Continuous (fun t : ℝ => t ^ 2 / 6 + t ^ 4 / 180) := by
    fun_prop
  have hc :
      Continuous (fun t : ℝ =>
        1 - Real.sinc t * Real.exp (t ^ 2 / 6 + t ^ 4 / 180)) :=
    continuous_const.sub
      (Real.continuous_sinc.mul (Real.continuous_exp.comp hqcont))
  have h := compare_at_zero
    (g := fun t : ℝ =>
      1 - Real.sinc t * Real.exp (t ^ 2 / 6 + t ^ 4 / 180))
    (dg := fun t : ℝ =>
      Real.exp (t ^ 2 / 6 + t ^ 4 / 180) / t ^ 2 *
        ((1 - t ^ 2 / 3 - t ^ 4 / 45) * Real.sin t -
          t * Real.cos t))
    hx.le
    hc.continuousOn
    (by
      intro t ht
      exact hasDerivAt_weighted_sinc_complement t ht.1)
    (by
      intro t ht
      exact mul_nonneg
        (div_nonneg (Real.exp_pos _).le (sq_nonneg t))
        (quartic_trig_nonneg ht.1.le (le_trans ht.2.le hxπ.le)))
  have hzero :
      0 ≤ 1 - Real.sinc x * Real.exp (x ^ 2 / 6 + x ^ 4 / 180) := by
    simpa using h
  have hprod :
      Real.sin x / x * Real.exp (x ^ 2 / 6 + x ^ 4 / 180) ≤ 1 := by
    simpa only [Real.sinc_of_ne_zero hx.ne'] using (sub_nonneg.mp hzero)
  have hm := mul_le_mul_of_nonneg_right hprod
    (Real.exp_pos (-(x ^ 2 / 6 + x ^ 4 / 180))).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    mul_one, one_mul] at hm
  have hexp :
      -x ^ 2 / 6 - x ^ 4 / 180 = -(x ^ 2 / 6 + x ^ 4 / 180) := by
    ring
  rw [hexp]
  exact hm

end CubeSections.Sinc

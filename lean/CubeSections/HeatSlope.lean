-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Analysis
@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology
namespace CubeSections.HeatSlope

private lemma exp_four_thirds_le :
    Real.exp (4 / 3 : ℝ) ≤ (61 / 16 : ℝ) := by
  have hb : Real.exp (1 : ℝ) ≤ (68 / 25 : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have hb4 : Real.exp (1 : ℝ) ^ 4 ≤ (68 / 25 : ℝ) ^ 4 := by
    gcongr
  have hpow : Real.exp (4 / 3 : ℝ) ^ 3 = Real.exp (1 : ℝ) ^ 4 := by
    calc
      Real.exp (4 / 3 : ℝ) ^ 3 =
          Real.exp ((4 / 3 : ℝ) + (4 / 3 : ℝ) + (4 / 3 : ℝ)) := by
            rw [Real.exp_add, Real.exp_add]
            ring
      _ = Real.exp ((1 : ℝ) + 1 + 1 + 1) := by norm_num
      _ = Real.exp (1 : ℝ) ^ 4 := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
        ring
  by_contra h
  have hc : (61 / 16 : ℝ) < Real.exp (4 / 3 : ℝ) := lt_of_not_ge h
  have hlt : (61 / 16 : ℝ) ^ 3 < Real.exp (4 / 3 : ℝ) ^ 3 := by
    gcongr
  rw [hpow] at hlt
  norm_num at hb4 hlt
  linarith

private lemma exp_chord_bound (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 4 / 3) :
    Real.exp x ≤ 1 + (135 / 64 : ℝ) * x := by
  have hconv := convexOn_exp.2
    (show (0 : ℝ) ∈ (Set.univ : Set ℝ) from Set.mem_univ _)
    (show (4 / 3 : ℝ) ∈ (Set.univ : Set ℝ) from Set.mem_univ _)
    (show 0 ≤ 1 - 3 * x / 4 by linarith)
    (show 0 ≤ 3 * x / 4 by positivity)
    (show 1 - 3 * x / 4 + 3 * x / 4 = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have harg : 3 * x / 4 * (4 / 3 : ℝ) = x := by ring
  rw [harg] at hconv
  have hmul :
      (3 * x / 4) * Real.exp (4 / 3 : ℝ) ≤
        (3 * x / 4) * (61 / 16 : ℝ) :=
    mul_le_mul_of_nonneg_left exp_four_thirds_le (by positivity)
  nlinarith only [hconv, hmul]

private lemma exp_profile_bound (q u : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ 8 / 3)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    Real.exp ((1 - u ^ 2) * q / 2) ≤
      1 + (135 / 128 : ℝ) * q * (1 - u ^ 2) := by
  have hu2 : u ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]
  have hx0 : 0 ≤ (1 - u ^ 2) * q / 2 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hu2) hq0) (by norm_num)
  have hx1 : (1 - u ^ 2) * q / 2 ≤ 4 / 3 := by
    have hm : 0 ≤ u ^ 2 * q := mul_nonneg (sq_nonneg u) hq0
    nlinarith
  calc
    Real.exp ((1 - u ^ 2) * q / 2) ≤
        1 + (135 / 64 : ℝ) * ((1 - u ^ 2) * q / 2) :=
      exp_chord_bound _ hx0 hx1
    _ = 1 + (135 / 128 : ℝ) * q * (1 - u ^ 2) := by ring

private lemma integral_profile_polynomial (q j : ℝ) :
    (∫ u in (0 : ℝ)..1,
      j * u ^ 2 * (1 + (135 / 128 : ℝ) * q * (1 - u ^ 2))) =
      j / 3 + (9 / 64 : ℝ) * j * q := by
  have hfun :
      (fun u : ℝ =>
        j * u ^ 2 * (1 + (135 / 128 : ℝ) * q * (1 - u ^ 2))) =
      (fun u : ℝ =>
        (j + (135 / 128 : ℝ) * j * q) * u ^ 2 -
          ((135 / 128 : ℝ) * j * q) * u ^ 4) := by
    funext u
    ring
  have h₁ : IntervalIntegrable
      (fun u : ℝ => (j + (135 / 128 : ℝ) * j * q) * u ^ 2)
      volume (0 : ℝ) 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h₂ : IntervalIntegrable
      (fun u : ℝ => ((135 / 128 : ℝ) * j * q) * u ^ 4)
      volume (0 : ℝ) 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [hfun, intervalIntegral.integral_sub h₁ h₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  norm_num [integral_pow]; ring

theorem general_bound (q j : ℝ) (g : ℝ → ℝ) (hj : 0 ≤ j) (hjq : j ≤ q)
    (hc : ContinuousOn g (Icc 0 1))
    (hs : ∀ u ∈ Icc (0:ℝ) 1, g u ≤ j*u^2*Real.exp ((1-u^2)*q/2))
    (hl : (∫ u in (0:ℝ)..1, g u) ≤ 1) :
    (∫ u in (0:ℝ)..1, g u) - j/3 ≤ (9/64)*q^2 := by
  have hq0 : 0 ≤ q := hj.trans hjq
  by_cases hq : q ≤ 8 / 3
  · have hg : IntervalIntegrable g volume (0 : ℝ) 1 := by
      apply ContinuousOn.intervalIntegrable
      simpa only [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hc
    have hp : IntervalIntegrable
        (fun u : ℝ =>
          j * u ^ 2 * (1 + (135 / 128 : ℝ) * q * (1 - u ^ 2)))
        volume (0 : ℝ) 1 := by
      apply Continuous.intervalIntegrable
      fun_prop
    have hb :
        (∫ u in (0 : ℝ)..1, g u) ≤
          ∫ u in (0 : ℝ)..1,
            j * u ^ 2 * (1 + (135 / 128 : ℝ) * q * (1 - u ^ 2)) := by
      apply intervalIntegral.integral_mono_on (by norm_num) hg hp
      intro u hu
      exact (hs u hu).trans
        (mul_le_mul_of_nonneg_left
          (exp_profile_bound q u hq0 hq hu)
          (mul_nonneg hj (sq_nonneg u)))
    rw [integral_profile_polynomial] at hb
    have hjqmul : j * q ≤ q ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hjq) hq0]
    nlinarith
  · have hq' : (8 / 3 : ℝ) < q := lt_of_not_ge hq
    have hq2 : (64 / 9 : ℝ) ≤ q ^ 2 := by
      nlinarith [sq_nonneg (q - 8 / 3)]
    nlinarith

end CubeSections.HeatSlope

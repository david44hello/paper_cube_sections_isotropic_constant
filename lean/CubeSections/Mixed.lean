-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Analysis
@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology
namespace CubeSections.Mixed

theorem coarse {k m M T U Z D a : ℝ} (hk : 0 < k) (hm : 0 < m) (hm' : m ≤ 0.006)
    (hM : M ≤ m*T) (hT : T ≤ 1.5*k + 2*M) (hu : U ≤ 2/3*k + 0.4/3*m*k)
    (ha : 0 ≤ a) (ha' : a^2 ≤ 0.30)
    (hZ : 1.5*(a^2-a*Real.sqrt 0.30)*m*k -
      2*a*Real.sqrt k*Real.sqrt (m*(T-3*k+2.25*U)) ≤ 2*Z)
    (hD : |D - 2*Z - 0.4*k| ≤ 0.9*M) :
    (0.4 - 3.38*m)*k ≤ D := by
  have hmk : 0 < m * k := mul_pos hm hk
  have hM_bound : M ≤ 1.52 * m * k := by
    by_cases hM0 : M ≤ 0
    · nlinarith only [hM0, hmk]
    · have hM0' : 0 ≤ M := le_of_lt (lt_of_not_ge hM0)
      have hTm := mul_le_mul_of_nonneg_left hT (le_of_lt hm)
      have hmm := mul_le_mul_of_nonneg_right hm' hM0'
      nlinarith only [hM, hTm, hmm, hmk]
  have hinner : T - 3*k + 2.25*U ≤ 3.34*m*k := by
    nlinarith only [hT, hu, hM_bound]
  have hrad :
      k * (m * (T - 3*k + 2.25*U)) ≤ 3.34 * (m*k)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hinner (le_of_lt hmk)]
  have hroot :
      Real.sqrt k * Real.sqrt (m*(T-3*k+2.25*U)) ≤
        Real.sqrt 3.34 * (m*k) := by
    calc
      Real.sqrt k * Real.sqrt (m*(T-3*k+2.25*U)) =
          Real.sqrt (k * (m*(T-3*k+2.25*U))) := by
            rw [Real.sqrt_mul (le_of_lt hk)]
      _ ≤ Real.sqrt (3.34 * (m*k)^2) := Real.sqrt_le_sqrt hrad
      _ = Real.sqrt 3.34 * (m*k) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3.34),
          Real.sqrt_sq_eq_abs, abs_of_pos hmk]
  have hsqrt_product :
      Real.sqrt (3.34 : ℝ) * Real.sqrt 0.30 ≤ 1.0015 := by
    calc
      Real.sqrt (3.34 : ℝ) * Real.sqrt 0.30 =
          Real.sqrt ((3.34 : ℝ) * 0.30) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3.34)]
      _ ≤ Real.sqrt ((1.0015 : ℝ)^2) :=
        Real.sqrt_le_sqrt (by norm_num)
      _ = 1.0015 := by
        rw [Real.sqrt_sq_eq_abs]
        norm_num
  have hab : a ≤ Real.sqrt 0.30 := by
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg ha] using
      (Real.sqrt_le_sqrt ha')
  have hac : a ≤ Real.sqrt 3.34 :=
    hab.trans (Real.sqrt_le_sqrt (by norm_num : (0.30 : ℝ) ≤ 3.34))
  have hfactor :
      0 ≤ (Real.sqrt 0.30 - a) * (2*Real.sqrt 3.34 - 1.5*a) := by
    apply mul_nonneg (sub_nonneg.mpr hab)
    linarith only [hac, Real.sqrt_nonneg (3.34 : ℝ)]
  have hquad :
      -(2.003 : ℝ) ≤
        1.5*(a^2-a*Real.sqrt 0.30) - 2*a*Real.sqrt 3.34 := by
    nlinarith only [hfactor, hsqrt_product]
  have hscaled :=
    mul_le_mul_of_nonneg_right hquad (le_of_lt hmk)
  have hcross :=
    mul_le_mul_of_nonneg_left hroot
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha)
  have hZ_bound : -(2.003 : ℝ)*m*k ≤ 2*Z := by
    nlinarith only [hZ, hscaled, hcross]
  have hD_lower := (abs_le.mp hD).1
  nlinarith only [hD_lower, hZ_bound, hM_bound, hmk]

end CubeSections.Mixed

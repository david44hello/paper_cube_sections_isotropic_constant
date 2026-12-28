-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.FourierUpper
public import CubeSections.UpperBL
public import CubeSections.VolumeLower
@[expose] public section
noncomputable section
namespace CubeSections.Section
open Real MeasureTheory
open scoped RealInnerProductSpace

variable {N k : ℕ} (S : Section N k)

/-- Proposition 2.1, upper bound for m ≤ 0.02 with cubic term 0.264 ∑ ρᵢ³. -/
theorem volume_upper (hBL : Published.GeometricBL) (hm : S.m ≤ 0.02) :
    S.logVol - k * log (6/π) ≤ -0.3 * S.δ + 0.264 * ∑ i, S.ρ i ^ 3 := by
  let Z := ∫ y : E k, ∏ i, |sinc ⟪SecondBL.col S i, y⟫|
  have hv : 0 < S.vol := S.vol_pos
  have he : S.vol / (2:ℝ)^N ≤ (2*π)^(-(k:ℝ)) * Z :=
    FourierUpper.vol_div_pow_le_integral_abs_sinc S (UpperBL.integrable_abs_sinc_prod S hBL hm)
  have hz : 0 < Z :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) he) (by positivity)
  have hf := Real.log_le_log (by positivity) he
  have hb : (√(6*π))⁻¹^k * Z ≤ exp (-0.15*S.δ + 0.132*∑ i, S.ρ i^3) :=
    UpperBL.integral_abs_sinc_prod_le_exp S hBL hm
  have ht := Real.log_le_log (by positivity) hb
  rw [Real.log_div hv.ne' (by positivity), Real.log_pow, Real.log_mul (by positivity) hz.ne',
    Real.log_rpow (by positivity), Real.log_mul (by norm_num) pi_pos.ne'] at hf
  rw [Real.log_mul (by positivity) hz.ne', Real.log_pow, Real.log_inv,
    Real.log_sqrt (by positivity), Real.log_mul (by norm_num) pi_pos.ne', Real.log_exp] at ht
  rw [logVol, Real.log_div hv.ne' (by positivity), Real.log_pow, Nat.cast_sub S.hdim.le,
    Real.log_div (by norm_num) pi_pos.ne']
  linarith only [ht,hf]

end CubeSections.Section

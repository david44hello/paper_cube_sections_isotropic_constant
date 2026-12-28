-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
public import CubeSections.LogBounds
@[expose] public section
noncomputable section
open Real
namespace CubeSections

/-- Corollary 1.5 as a consequence of the three uniform expansions.
All three estimates use the same section and the same parameter bound. -/
theorem gap_of_expansions {m₀ : ℝ}
    (hv : Volume m₀) (hi : InertiaExpansion m₀) (hd : Determinant m₀) : Gap m₀ := by
  obtain ⟨A, hA, va⟩ := hv
  obtain ⟨B, hB, ib⟩ := hi
  obtain ⟨C, hC, dc⟩ := hd
  refine ⟨A+B+C, by positivity, ?_⟩
  intro N k S hm
  have h₁ := abs_le.mp (va S hm)
  have h₂ := abs_le.mp (ib S hm)
  have h₃ := abs_le.mp (dc S hm)
  unfold Section.G mainConstant
  apply abs_le.mpr
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

namespace Section
variable {N k : ℕ} (S : Section N k)

theorem t_square : S.t^2 = S.δ / k :=
  Real.sq_sqrt (div_nonneg S.δ_pos.le S.k_pos.le)

theorem t_mul : S.t * k = √((k:ℝ)*S.δ) := by
  rw [t, Real.sqrt_div S.δ_pos.le, Real.sqrt_mul S.k_pos.le]
  have hp := S.k_pos
  have hr := Real.sq_sqrt hp.le
  field_simp
  nlinarith only [congrArg (fun u => u * √S.δ) hr]

theorem a_pos (h : S.m < 1/2) : 0 < S.a := by
  have ha : √(2*S.m) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  exact div_pos (by norm_num) (sub_pos.mpr ha)

theorem t_small (h : S.δ / k ≤ 2/1000000) : S.t ≤ 0.001415 := by
  nlinarith only [h, S.t_square]

theorem a_small (h : S.m ≤ 1/4) : S.a ≤ 6.83 := by
  have ha : √(2*S.m) < 0.70711 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  apply (div_le_iff₀ (by linarith : 0 < 1 - √(2*S.m))).mpr
  linarith

theorem exceptional_lower
    (hg : S.logVol + S.D - k ≤ S.G)
    (hv : -(9/4) * √((k:ℝ)*S.δ) ≤ S.logVol - k*log (6/π))
    (hi : |S.D - 0.4*k| ≤ 0.9*S.a^2*S.δ + 3.8*S.a*√((k:ℝ)*S.δ)) :
    mainConstant - (2.25 + 3.8*S.a)*S.t - 0.9*S.a^2*S.t^2 ≤ S.G / k := by
  apply (le_div_iff₀ S.k_pos).mpr
  have hsq : S.t^2 * k = S.δ := by rw [S.t_square, div_mul_cancel₀ _ S.k_pos.ne']
  unfold mainConstant
  linarith only [hg, hv, (abs_le.mp hi).1, S.t_mul,
    congrArg (fun v => S.a*v) S.t_mul, congrArg (fun v => S.a^2*v) hsq]

theorem sign_exceptional (hm : S.m ≤ 1/4) (hd : S.δ / k ≤ 2/1000000)
    (h : mainConstant - (2.25 + 3.8*S.a)*S.t - 0.9*S.a^2*S.t^2 ≤ S.G / k) :
    (k:ℝ) / 500 < S.G := by
  have ha := S.a_pos (by linarith)
  have ht : 0 ≤ S.t := Real.sqrt_nonneg _
  have hau := S.a_small hm
  have hp := mul_le_mul (show 2.25 + 3.8*S.a ≤ 2.25 + 3.8*6.83 by linarith)
    (S.t_small hd) ht (by norm_num)
  have hq := mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hau 2) (by norm_num : (0:ℝ) ≤ 0.9))
    (S.t_square.trans_le hd) (sq_nonneg S.t) (by norm_num)
  have low : (1:ℝ)/500 < S.G / k := by
    unfold mainConstant at h
    linarith only [h, hp, hq, LogBounds.leading]
  linarith only [(lt_div_iff₀ S.k_pos).mp low]

theorem sign_of_lower_bounds (hm : S.m ≤ 0.006)
    (hg : S.logVol + S.D - k ≤ S.G)
    (hv : -0.024*k < S.logVol - k*log (6/π))
    (hi : (0.4 - 3.38*S.m)*k ≤ S.D) :
    (k:ℝ)/500 < S.G := by
  linarith only [hg, hv, hi, S.k_pos, mul_lt_mul_of_pos_left LogBounds.leading S.k_pos,
    mul_le_mul_of_nonneg_right hm S.k_pos.le]

end Section

theorem per_constraint_of_gap {m₀ : ℝ} (hm₀ : m₀ < 1/2) (hg : Gap m₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N k : ℕ} (S : Section N k), S.m ≤ m₀ →
      |S.G / k - mainConstant| ≤ C * S.t^2 := by
  obtain ⟨C, hC, est⟩ := hg
  refine ⟨C + 3/175, by positivity, ?_⟩
  intro N k S hm
  have hs : √S.m ≤ 1 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  have hscale : C * S.scale ≤ C * S.δ := mul_le_mul_of_nonneg_left
    (by simpa [Section.scale] using mul_le_mul_of_nonneg_right hs S.δ_pos.le) hC
  have h := abs_le.mp ((est S hm).trans hscale)
  rw [S.t_square, ← mul_div_assoc, div_sub' S.k_pos.ne', abs_div,
    abs_of_pos S.k_pos]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [h.1], by linarith [h.2, S.δ_pos]⟩)
    S.k_pos.le

end CubeSections

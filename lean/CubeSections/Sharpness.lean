-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Results
public import CubeSections.BrascampLieb
@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace CubeSections

namespace Section
variable {N k : ℕ} (S : Section N k)

theorem isotropic_eq :
    S.isotropic = exp (-S.G / (2*((N-k : ℕ) : ℝ))) / √12 := by
  have hn : 0 < ((N-k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt S.hdim
  have hi : 0 < S.isotropic := by
    have hd := S.cov_posDef.det_pos
    have hv := S.vol_pos
    unfold isotropic
    positivity
  rw [S.gap_isotropic, neg_div, mul_div_cancel_left₀ _ (by positivity),
    exp_neg, exp_log (by positivity), one_div, inv_inv, mul_div_cancel_left₀ _ (by positivity)]

/-- Quantitative form of the strict slicing estimate when m ≤ 0.006. -/
theorem isotropic_exp (hm : S.m ≤ 0.006) :
    S.isotropic < exp (-(k:ℝ) / (1000*((N-k : ℕ) : ℝ))) / √12 := by
  have hn : 0 < ((N-k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt S.hdim
  rw [S.isotropic_eq]
  refine div_lt_div_of_pos_right (exp_lt_exp.mpr ?_) (by positivity)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_lt_mul_of_pos_right (sign BL.geometric S hm) hn]

end Section

namespace Examples

/-- For one normal and equal squared projections 1/N, the gap converges
to the leading constant and the isotropic constant tends to the cube value. -/
theorem limit (S : ∀ r : ℕ, Section ((r+167)*1) 1)
    (hm : ∀ r, (S r).m = ((r+167:ℕ):ℝ)⁻¹)
    (hd : ∀ r, (S r).δ = (1:ℝ)/((r+167:ℕ):ℝ)) :
    Tendsto (fun r => (S r).G) atTop (𝓝 mainConstant) ∧
    Tendsto (fun r => (S r).isotropic) atTop (𝓝 (1 / √12)) := by
  obtain ⟨C,_,h⟩ := gap_expansion BL.geometric (m₀ := 1/4) (by norm_num) (by norm_num)
  have hr : Tendsto (fun r : ℕ => ((r+167:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 167)
  have hδ : Tendsto (fun r => (S r).δ) atTop (𝓝 0) := by
    simp_rw [hd, one_div]
    exact hr.inv_tendsto_atTop
  have hscale : Tendsto (fun r => C * (S r).scale) atTop (𝓝 0) := by
    simp_rw [Section.scale, hm]
    simpa only [Pi.inv_apply, sqrt_zero, zero_mul, mul_zero] using
      (hr.inv_tendsto_atTop.sqrt.mul hδ).const_mul C
  have hgap : Tendsto (fun r => (S r).G) atTop (𝓝 mainConstant) := by
    have ht : Tendsto (fun r => (S r).G - (mainConstant - 3/175*(S r).δ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun r => ?_) hscale
      have hu : (S r).m ≤ 1/4 := by
        rw [hm, ← one_div]
        apply one_div_le_one_div_of_le (by norm_num)
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) r]
      simpa only [Real.norm_eq_abs, Nat.cast_one, one_mul] using h (S r) hu
    have hj := ht.add (tendsto_const_nhds (x := mainConstant) |>.sub (hδ.const_mul (3/175)))
    rw [mul_zero, sub_zero, zero_add] at hj
    exact hj.congr (fun r => sub_add_cancel _ _)
  refine ⟨hgap, ?_⟩
  have hn : Tendsto (fun r : ℕ => (2:ℝ) * (((r+167)*1-1:ℕ):ℝ)) atTop atTop := by
    simp only [Nat.mul_one, show ∀ r : ℕ, r+167-1 = r+166 from fun r => by omega]
    exact (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 166)).const_mul_atTop
      (by norm_num)
  simp_rw [Section.isotropic_eq]
  simpa only [exp_zero] using (hgap.neg.div_atTop hn).rexp.div_const (√12)

end Examples
end CubeSections

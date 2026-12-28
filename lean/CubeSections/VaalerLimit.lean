-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Inputs.Published
public import CubeSections.HeatLimit
@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace CubeSections.Vaaler

private theorem gaussian_mass (n : ℕ) :
    (∫ x : E n, exp (-(π/4) * ‖x‖^2)) = (2 : ℝ)^n := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity : 0 < π / 4),
    finrank_euclideanSpace_fin, show π / (π/4) = 4 by field_simp,
    show (n : ℝ)/2 = (1/2:ℝ)*n by ring, Real.rpow_mul_natCast (by norm_num),
    ← Real.sqrt_eq_rpow]
  norm_num

variable {N k : ℕ} (S : Section N k)

def gaussianMass (s : ℝ) :=
  (∫ x : E N, exp (-(π/4) * ‖x‖^2) * S.weight s x) / (√s)^k

private theorem split_mass {s : ℝ} (hs : 0 < s) :
    gaussianMass S s = (2:ℝ)^(N-k) *
      ∫ y : E k, gaussian y * exp (-(π/4) * s * ‖y‖^2) := by
  let g (y : E k) := exp (-‖y‖^2 / (2*s)) * exp (-(π/4) * ‖y‖^2)
  have ht : (∫ x : E N, exp (-(π/4)*‖x‖^2) * S.weight s x) =
      (2:ℝ)^(N-k) * ∫ y, g y := by
    rw [Split.integral_join S, ← gaussian_mass, ← integral_prod_mul]
    apply integral_congr_ae
    filter_upwards with p
    dsimp only [g]
    rw [Split.norm_join_sq, Split.weight_join, mul_add, exp_add]
    ring
  have h := Measure.integral_comp_smul_of_nonneg volume g (√s) (hR := sqrt_nonneg _)
  rw [finrank_euclideanSpace_fin, smul_eq_mul, ← div_eq_inv_mul] at h
  rw [gaussianMass, ht, mul_div_assoc, ← h]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  dsimp only [g, gaussian]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, sq_sqrt hs.le]
  congr 2 <;> field_simp

theorem gaussianMass_limit :
    Tendsto (gaussianMass S) (𝓝[>] (0:ℝ))
      (𝓝 ((2:ℝ)^(N-k) * (2*π)^((k:ℝ)/2))) := by
  let h (s : ℝ) (y : E k) := gaussian y * exp (-(π/4) * s * ‖y‖^2)
  have hmeas : ∀ᶠ s in 𝓝[>] (0:ℝ), AEStronglyMeasurable (h s) volume := by
    filter_upwards with s
    exact (show Continuous (h s) by unfold h gaussian; fun_prop).aestronglyMeasurable
  have hle : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᵐ y : E k, ‖h s y‖ ≤ gaussian y := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    filter_upwards with y
    unfold h gaussian
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    apply mul_le_of_le_one_right (exp_pos _).le
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) hs'.le) (sq_nonneg _)
  have ht (y : E k) : Tendsto (fun s => h s y) (𝓝[>] (0:ℝ)) (𝓝 (gaussian y)) := by
    have hc : Continuous (fun s => h s y) := by unfold h; fun_prop
    simpa [h] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hlim := tendsto_integral_filter_of_dominated_convergence gaussian
    hmeas hle (gaussian_integrable k) (Eventually.of_forall ht)
  rw [← gaussian_integral k]
  refine (tendsto_const_nhds.mul hlim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using (split_mass S hs).symm

theorem volume_of_mass
    (h : ∀ {s : ℝ}, 0 < s → (∫ x : E N, exp (-(π/4) * ‖x‖^2) * S.weight s x)
      ≤ ∫ x in cube N, S.weight s x) :
    (2:ℝ)^(N-k) ≤ S.vol := by
  have hc : (2:ℝ)^(N-k) * (2*π)^((k:ℝ)/2) ≤ (2*π)^((k:ℝ)/2) * S.vol := by
    refine le_of_tendsto_of_tendsto (gaussianMass_limit S) S.scaledMass_limit ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact div_le_div_of_nonneg_right (h hs) (pow_nonneg (sqrt_nonneg _) _)
  rw [mul_comm] at hc
  exact le_of_mul_le_mul_left hc (by positivity)

end CubeSections.Vaaler

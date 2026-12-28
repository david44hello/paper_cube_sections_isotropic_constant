-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Analysis

/-! The multivariate Gaussian integral used just before (energy-jensen) in §4. -/

@[expose] public section
noncomputable section
namespace CubeSections.GaussianEnergy

open MeasureTheory Matrix Real
open scoped MatrixOrder

variable {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ} {β : ℝ}

/-- Translate the quadratic form by the solution of 2β U c = b. -/
lemma complete_square (hU : U.PosDef) (hβ : 0 < β) (b x : Fin k → ℝ) :
    let c := (2 * β)⁻¹ • (U⁻¹ *ᵥ b)
    x ⬝ᵥ b - β * (x ⬝ᵥ U *ᵥ x) =
      -β * ((x - c) ⬝ᵥ U *ᵥ (x - c)) + (b ⬝ᵥ U⁻¹ *ᵥ b) / (4 * β) := by
  have hu : U *ᵥ (U⁻¹ *ᵥ b) = b := by
    rw [mulVec_mulVec, mul_nonsing_inv U (isUnit_iff_ne_zero.mpr hU.det_pos.ne'), one_mulVec]
  have hcross : (U⁻¹ *ᵥ b) ⬝ᵥ U *ᵥ x = x ⬝ᵥ b := by
    rw [hU.isHermitian.isSymm.dotProduct_mulVec_comm, hu]
  simp only [mulVec_sub, mulVec_smul, hu, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hcross, dotProduct_comm (U⁻¹ *ᵥ b) b]
  field_simp
  ring

/-- The positive square root converts the quadratic form to a squared Euclidean norm. -/
lemma norm_sq_sqrt (hU : U.PosSemidef) (x : EuclideanSpace ℝ (Fin k)) :
    ‖(CFC.sqrt U).toEuclideanLin x‖ ^ 2 = x.ofLp ⬝ᵥ U *ᵥ x.ofLp := by
  let S := CFC.sqrt U
  have hS : Sᵀ * S = U := by
    rw [show Sᵀ = S from (CFC.sqrt_nonneg U).posSemidef.isHermitian.isSymm.eq]
    exact CFC.sqrt_mul_sqrt_self U hU.nonneg
  calc
    _ = (S *ᵥ x.ofLp) ⬝ᵥ (S *ᵥ x.ofLp) := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rfl
    _ = x.ofLp ⬝ᵥ (Sᵀ * S) *ᵥ x.ofLp := by
      rw [← mulVec_mulVec, dotProduct_mulVec x.ofLp Sᵀ, vecMul_transpose]
    _ = _ := by rw [hS]

/-- Integration of the centered Gaussian, including the determinant of the substitution. -/
theorem integral_centered (hU : U.PosDef) (hβ : 0 < β) :
    (∫ x : EuclideanSpace ℝ (Fin k), exp (-β * (x.ofLp ⬝ᵥ U *ᵥ x.ofLp))) =
      (π / β) ^ ((k : ℝ) / 2) * (√U.det)⁻¹ := by
  let L := (CFC.sqrt U).toEuclideanLin
  have hd : LinearMap.det L = √U.det := by
    unfold L
    rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, hU.posSemidef.det_sqrt,
      RCLike.sqrt_of_nonneg hU.det_pos.le]
    rfl
  have hn : LinearMap.det L ≠ 0 := hd.symm ▸ (Real.sqrt_pos.mpr hU.det_pos).ne'
  have hg : Continuous (fun y : EuclideanSpace ℝ (Fin k) => exp (-β * ‖y‖ ^ 2)) := by
    fun_prop
  simp_rw [← norm_sq_sqrt hU.posSemidef]
  rw [← integral_map L.continuous_of_finiteDimensional.aemeasurable hg.aestronglyMeasurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), hd, abs_of_nonneg (by positivity), smul_eq_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm hβ, finrank_euclideanSpace_fin, mul_comm]

/-- Gaussian evaluation with a linear term, as used before (energy-jensen). -/
theorem integral_gaussian_energy (hU : U.PosDef) (hβ : 0 < β) (b : Fin k → ℝ) :
    (∫ θ : EuclideanSpace ℝ (Fin k),
      exp (θ.ofLp ⬝ᵥ b - β * (θ.ofLp ⬝ᵥ U *ᵥ θ.ofLp))) =
      (π / β) ^ ((k : ℝ) / 2) * (√U.det)⁻¹ * exp ((b ⬝ᵥ U⁻¹ *ᵥ b) / (4 * β)) := by
  let c : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 ((2 * β)⁻¹ • (U⁻¹ *ᵥ b))
  rw [← integral_centered hU hβ, ← integral_sub_right_eq_self
    (fun x : EuclideanSpace ℝ (Fin k) => exp (-β * (x.ofLp ⬝ᵥ U *ᵥ x.ofLp))) c,
    ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with θ
  rw [← Real.exp_add, complete_square hU hβ]
  rfl

/-- The evaluated integral is positive, hence the Bochner integrand is integrable. -/
theorem integrable_gaussian_energy (hU : U.PosDef) (hβ : 0 < β) (b : Fin k → ℝ) :
    Integrable (fun θ : EuclideanSpace ℝ (Fin k) =>
      exp (θ.ofLp ⬝ᵥ b - β * (θ.ofLp ⬝ᵥ U *ᵥ θ.ofLp))) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_gaussian_energy hU hβ b]
  have := hU.det_pos
  positivity

end CubeSections.GaussianEnergy

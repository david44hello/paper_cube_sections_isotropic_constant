-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.EigenError
public import CubeSections.MZero

@[expose] public section
noncomputable section
open Matrix MeasureTheory Real
open scoped Matrix Matrix.Norms.Frobenius

namespace CubeSections.Section
open LinearIdentity RemainderR
variable {N k : ℕ} (S : Section N k)

def correction : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => ∫ z, WPW S.A (S.X z) i j ∂S.law

def coordError := diagonal S.Dcoord - (2/5:ℝ) • diagonal S.ρ
def normalError := S.correction - (2/15:ℝ) • diagonal S.ρ
def weightError := diagonal S.ρ * (meanWB S - (8/15:ℝ) • 1)

def eigenBlock (D : Matrix (Fin N) (Fin N) ℝ) := S.Vᵀ * D * S.V

theorem eigenBlock_norm (D : Matrix (Fin N) (Fin N) ℝ) :
    ‖S.eigenBlock D‖^2 = ‖S.Qᵀ * D * S.Q‖^2 := by
  let X := S.Qᵀ * D * S.Q
  have h : S.eigenBlock D = S.rotationᵀ * X * S.rotation := by
    unfold eigenBlock V X
    rw [transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [h, Weighted.frobenius_sq, Weighted.frobenius_sq, transpose_mul, transpose_mul,
    transpose_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc _ S.rotation,
    S.rotation_right, Matrix.mul_one, Matrix.trace_mul_comm]
  change (((Xᵀ * S.rotation) * (S.rotationᵀ * X))).trace = (X * Xᵀ).trace
  rw [← Matrix.mul_assoc, Matrix.mul_assoc Xᵀ, S.rotation_right, Matrix.mul_one,
    Matrix.trace_mul_comm]

theorem eigenBlock_le (D : Matrix (Fin N) (Fin N) ℝ) : ‖S.eigenBlock D‖^2 ≤ ‖D‖^2 := by
  rw [S.eigenBlock_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (MZero.compress_le S D) 2

theorem residual_eq (hm : S.m < 1/2) :
    S.residual = (1/2:ℝ) • S.eigenBlock S.coordError -
      (3/2:ℝ) • S.eigenBlock S.normalError + (9/8:ℝ) • S.eigenBlock S.weightError := by
  have hlin := linear_matrix S hm
  rw [det_r_matrix S hm] at hlin
  have he := congrArg (fun D => S.Vᵀ * D * S.V) hlin
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, S.V_orth, S.V_cov] at he
  have hl : Matrix.of S.lowError = (3:ℝ) • diagonal S.eigen - 1 -
      (3/5:ℝ) • S.compressedWeights := by
    ext i j
    by_cases h : i = j <;> simp [lowError, h]
  rw [residual, hl]
  unfold eigenBlock coordError normalError weightError compressedWeights rotatedB bMatrix correction
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  linear_combination (norm := module) (3/2 : ℝ) • he

private theorem norm_three {d : ℕ} (X Y Z : Matrix (Fin d) (Fin d) ℝ) :
    ‖(1/2:ℝ) • X - (3/2:ℝ) • Y + (9/8:ℝ) • Z‖^2 ≤
    9 * (‖X‖^2 + ‖Y‖^2 + ‖Z‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
    (add_le_add_left (norm_sub_le _ _) _)) 2).trans ?_
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  norm_num
  nlinarith only [sq_nonneg (‖X‖/2-3/2*‖Y‖), sq_nonneg (‖X‖/2-9/8*‖Z‖),
    sq_nonneg (3/2*‖Y‖-9/8*‖Z‖), sq_nonneg ‖X‖, sq_nonneg ‖Y‖, sq_nonneg ‖Z‖]

def residualConstant (m₀ C : ℝ) :=
  9 * (diagConstant m₀ + (2*C + 9/2*MZero.constant m₀) + wbConstant m₀)

theorem residual_estimate {m₀ C : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2)
    (h : ‖S.Qᵀ * (S.correction - (3/2:ℝ) • MZero.M₀ S) * S.Q‖^2 ≤ C*S.m*S.δ) :
    ‖S.residual‖^2 ≤ residualConstant m₀ C * S.m * S.δ := by
  have h₁ := (S.eigenBlock_le S.coordError).trans (det_r_Q S hm h₀)
  have h₂ : ‖S.eigenBlock S.normalError‖^2 ≤
      (2*C + 9/2*MZero.constant m₀)*S.m*S.δ := by
    rw [S.eigenBlock_norm]
    refine (MZero.normal_correction_le S hm h₀ S.correction).trans ?_
    linarith only [h]
  have h₃ := (S.eigenBlock_le S.weightError).trans (det_r_matrix_WB S hm h₀)
  rw [S.residual_eq (hm.trans_lt h₀)]
  refine (norm_three _ _ _).trans ?_
  unfold residualConstant
  linarith only [h₁,h₂,h₃]

end CubeSections.Section

namespace CubeSections
open RemainderR

/-- A uniform bound on the difference between the two compressed normal
corrections suffices for Theorem 1.4. -/
theorem determinant_of_compression (hBL : Published.GeometricBL) {m₀ C : ℝ}
    (h₀ : 0 < m₀) (h₁ : m₀ < 1/2)
    (hc : ∀ {N k : ℕ} (S : Section N k), S.m ≤ m₀ →
      ‖S.Qᵀ * (S.correction - (3/2:ℝ) • MZero.M₀ S) * S.Q‖^2 ≤ C*S.m*S.δ) :
    Determinant m₀ := by
  let A := 2 * Section.residualConstant m₀ C + 18 * bConstant m₀
  apply determinant_of_low hBL h₀ h₁ (abs_nonneg A)
  intro N k S hm
  have h := S.low_of_residual hm h₁ (S.residual_estimate hm h₁ (hc S hm))
  have hh : A*S.m*S.δ ≤ |A| * S.m*S.δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) S.m_pos.le) S.δ_pos.le
  exact ⟨h.largeMass.trans hh, h.lowNorm.trans hh⟩

end CubeSections

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.SmallEigen
public import CubeSections.LinearIdentity
public import CubeSections.Weighted
@[expose] public section
noncomputable section
namespace CubeSections.Section
open Matrix MeasureTheory Finset Real
open scoped Matrix Matrix.Norms.Frobenius
variable {N k : ℕ} (S : Section N k)

/-- The intrinsic covariance eigenbasis and the corresponding ambient columns. -/
def rotation : Matrix (Fin (N-k)) (Fin (N-k)) ℝ := S.cov_posDef.isHermitian.eigenvectorUnitary
def V := S.Q * S.rotation
def compressedWeights := S.Vᵀ * diagonal S.ρ * S.V
def approx (i : Fin (N-k)) := 3/5 * S.compressedWeights i i

theorem rotation_left : S.rotationᵀ * S.rotation = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, rotation] using
    Unitary.coe_star_mul_self S.cov_posDef.isHermitian.eigenvectorUnitary

theorem rotation_right : S.rotation * S.rotationᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, rotation] using
    Unitary.coe_mul_star_self S.cov_posDef.isHermitian.eigenvectorUnitary

theorem rotation_diag : S.rotationᵀ * S.cov * S.rotation = diagonal S.eigen := by
  simpa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, rotation, eigen] using
    S.cov_posDef.isHermitian.conjStarAlgAut_star_eigenvectorUnitary

theorem V_orth : S.Vᵀ * S.V = 1 := by
  rw [V, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc S.rotationᵀ, S.Q_orth,
    Matrix.mul_one, S.rotation_left]

theorem V_resolve : S.V * S.Vᵀ = 1-S.P := by
  rw [V, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc S.Q, S.rotation_right,
    Matrix.mul_one, S.Q_projection, P]

theorem V_ker : S.A * S.V = 0 := by rw [V, ← Matrix.mul_assoc, S.Q_ker, Matrix.zero_mul]

theorem V_cov : S.Vᵀ * (S.Q * S.cov * S.Qᵀ) * S.V = diagonal S.eigen := by
  have h : S.Qᵀ * S.V = S.rotation := by rw [V, ← Matrix.mul_assoc, S.Q_orth, Matrix.one_mul]
  have h' : S.Vᵀ * S.Q = S.rotationᵀ := by rw [← h, transpose_mul, transpose_transpose]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h', Matrix.mul_assoc _ S.Qᵀ, h, S.rotation_diag]

theorem V_moment (i j : Fin (N-k)) :
    (∫ z, (∑ r, S.V r i * S.X z r) * (∑ r, S.V r j * S.X z r) ∂S.law) =
      diagonal S.eigen i j := by
  let f (b a : Fin N) (z : E (N-k)) := S.V a i * (S.X z a * S.X z b) * S.V b j
  have hc := S.X_cont
  have hi (b a) : Integrable (f b a) S.law := S.integral_continuous (by unfold f; fun_prop)
  have he (z : E (N-k)) : (∑ r, S.V r i * S.X z r) * (∑ r, S.V r j * S.X z r) =
      ∑ b, ∑ a, f b a z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by unfold f; ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ fun a _ => hi b a),
    ← S.V_cov, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ (fun a _ => hi b a), Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [transpose_apply, LinearIdentity.ambient_cov_entry]
  unfold f
  rw [integral_mul_const, integral_const_mul]

theorem V_col_sq (i : Fin (N-k)) : ∑ r, S.V r i ^ 2 = 1 := by
  simpa [Matrix.mul_apply, sq] using congrArg (fun M => M i i) S.V_orth

theorem V_row_sq (r : Fin N) : ∑ i, S.V r i ^ 2 = 1 - S.ρ r := by
  simpa [Matrix.mul_apply, sq, ρ] using congrArg (fun M => M r r) S.V_resolve

theorem weight_entry (i j : Fin (N-k)) :
    S.compressedWeights i j = ∑ r, S.V r i * S.ρ r * S.V r j := by
  rw [compressedWeights, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

theorem weight_diag (i : Fin (N-k)) :
    S.compressedWeights i i = ∑ r, S.ρ r * S.V r i ^ 2 := by
  rw [S.weight_entry]
  exact Finset.sum_congr rfl fun r _ => by ring

theorem approx_nonneg (i : Fin (N-k)) : 0 ≤ S.approx i := by
  rw [approx, S.weight_diag]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ =>
    mul_nonneg (S.ρ_nonneg r) (sq_nonneg _))

theorem approx_le (i : Fin (N-k)) : |S.approx i| ≤ S.m := by
  rw [abs_of_nonneg (S.approx_nonneg i), approx, S.weight_diag]
  have h : ∑ r, S.ρ r * S.V r i ^ 2 ≤ ∑ r, S.m * S.V r i ^ 2 :=
    Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (S.ρ_le_m r) (sq_nonneg _)
  rw [← Finset.mul_sum, S.V_col_sq] at h
  linarith [S.m_pos]

end CubeSections.Section

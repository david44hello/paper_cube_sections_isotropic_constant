-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
@[expose] public section
noncomputable section
open Real MeasureTheory
open scoped InnerProductSpace Matrix
namespace CubeSections.Examples

variable {k r : ℕ}

/-- Concatenate the bases in block order and divide each column by the square root of
the number of bases. -/
def equalMatrix (Q : Fin r → Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin (r*k)) ℝ :=
  Matrix.of fun i l =>
    let p := finProdFinEquiv.symm l
    Q p.1 i p.2 / √(r : ℝ)

@[simp] theorem equalMatrix_apply (Q : Fin r → Matrix (Fin k) (Fin k) ℝ)
    (a : Fin r) (i j : Fin k) :
    equalMatrix Q i (finProdFinEquiv (a, j)) = Q a i j / √(r : ℝ) := by
  simp only [equalMatrix, Matrix.of_apply, Equiv.symm_apply_apply]

theorem equalMatrix_rows (hr : 0 < r) (Q : Fin r → Matrix (Fin k) (Fin k) ℝ)
    (hQ : ∀ a, (Q a)ᵀ * Q a = 1) : equalMatrix Q * (equalMatrix Q)ᵀ = 1 := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  ext i j
  have hrow (a : Fin r) :
      ∑ t, Q a i t * Q a j t = (1 : Matrix (Fin k) (Fin k) ℝ) i j := by
    have h : Q a * (Q a)ᵀ = 1 := mul_eq_one_comm.mp (hQ a)
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun h i) j
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp
    (fun l : Fin (r*k) => equalMatrix Q i l * (equalMatrix Q)ᵀ l j), Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply, equalMatrix_apply, div_mul_div_comm,
    Real.mul_self_sqrt hr'.le, ← Finset.sum_div, hrow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Take any r ≥ 2 orthonormal bases in dimension k ≥ 1, allowing repetitions. -/
theorem exists_equal_of_orthogonal (k r : ℕ) (hk : 0 < k) (hr : 2 ≤ r)
    (Q : Fin r → Matrix (Fin k) (Fin k) ℝ) (hQ : ∀ a, (Q a)ᵀ * Q a = 1) :
    ∃ S : Section (r*k) k,
      (∀ (a : Fin r) (i j : Fin k), S.A i (finProdFinEquiv (a, j)) = Q a i j / √(r : ℝ)) ∧
      (∀ l, S.ρ l = (r : ℝ)⁻¹) ∧ S.m = (r : ℝ)⁻¹ ∧ S.δ = (k : ℝ) / r := by
  have hdim : k < r*k := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (show 1 < r from hr) hk
  obtain ⟨S, hA⟩ := Section.exists_for_matrix hk hdim (equalMatrix Q)
    (equalMatrix_rows (by omega) Q hQ)
  have hρ (l : Fin (r*k)) : S.ρ l = (r : ℝ)⁻¹ := by
    obtain ⟨⟨a, j⟩, rfl⟩ := finProdFinEquiv.surjective l
    have hcol : ∑ i, Q a i j * Q a i j = 1 := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq]
        using congrFun (congrFun (hQ a) j) j
    simp only [Section.ρ, Section.P, hA, Matrix.mul_apply, Matrix.transpose_apply,
      equalMatrix_apply, div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg r),
      ← Finset.sum_div, hcol, one_div]
  refine ⟨S, ?_, hρ, Finset.sup'_eq_of_forall _ S.ρ (fun l _ => hρ l), ?_⟩
  · intro a i j
    rw [hA, equalMatrix_apply]
  · calc
      S.δ = ∑ l, S.ρ l * (r : ℝ)⁻¹ := by simp only [Section.δ, sq, hρ]
      _ = (k : ℝ) / r := by rw [← Finset.sum_mul, S.sum_ρ, div_eq_mul_inv]

theorem exists_equal (k r : ℕ) (hk : 0 < k) (hr : 2 ≤ r) :
    ∃ S : Section (r*k) k, S.m = (r : ℝ)⁻¹ ∧ S.δ = (k : ℝ) / r := by
  obtain ⟨S, _, _, hm, hδ⟩ :=
    exists_equal_of_orthogonal k r hk hr (fun _ => 1) (by simp)
  exact ⟨S, hm, hδ⟩

end CubeSections.Examples

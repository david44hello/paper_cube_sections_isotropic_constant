-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Inputs.Published
@[expose] public section
noncomputable section
open Real MeasureTheory
open scoped InnerProductSpace
namespace CubeSections.BL

/-- The rank-one geometric Brascamp–Lieb Jacobian bound. -/
theorem jacobian {d r : ℕ} (v : Fin r → E d) (c : Fin r → ℝ)
    (hv : ∀ i, ‖v i‖ = 1) (hc : ∀ i, 0 < c i)
    (hres : ∀ y : E d, ∑ i, (c i * ⟪v i, y⟫_ℝ) • v i = y) (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (L : E d →L[ℝ] E d) (hL : ∀ y, L y = ∑ i, (c i * (a i * ⟪v i, y⟫_ℝ)) • v i) :
    ∏ i, (a i) ^ (c i) ≤ |L.det| := by
  have hs : L.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪L x, y⟫_ℝ = ⟪x, L y⟫_ℝ
    rw [hL, hL, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, inner_smul_right, real_inner_comm (v i) x]
    ring
  have hd : Module.finrank ℝ (E d) = d := finrank_euclideanSpace_fin
  let b := hs.eigenvectorBasis hd
  let w (j : Fin d) (i : Fin r) := c i * ⟪v i, b j⟫_ℝ ^ 2
  -- Each eigenvalue is a weighted arithmetic mean of the derivatives.
  have hw (j) : ∑ i, w j i = 1 := by
    have h := congrArg (fun y => ⟪y, b j⟫_ℝ) (hres (b j))
    simpa only [sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq,
      b.norm_eq_one, one_pow, w, sq, mul_assoc, one_mul] using h
  have he (j) : ∑ i, w j i * a i = hs.eigenvalues hd j := by
    have hj : L (b j) = hs.eigenvalues hd j • b j := hs.apply_eigenvectorBasis hd j
    calc
      _ = ⟪L (b j), b j⟫_ℝ := by
        rw [hL, sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_smul_left]
        unfold w
        ring
      _ = _ := by rw [hj, real_inner_smul_left, real_inner_self_eq_norm_sq,
        b.norm_eq_one, one_pow, mul_one]
  -- Parseval recovers the original weight of each derivative.
  have hw' (i) : ∑ j, w j i = c i := by
    unfold w
    rw [← Finset.mul_sum, b.sum_sq_inner_left, hv, one_pow, mul_one]
  calc
    ∏ i, (a i) ^ (c i) = ∏ i, ∏ j, (a i) ^ (w j i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_sum_of_pos (ha i), hw']
    _ = ∏ j, ∏ i, (a i) ^ (w j i) := Finset.prod_comm
    _ ≤ ∏ j, hs.eigenvalues hd j := by
      refine Finset.prod_le_prod₀ (fun j _ => Finset.prod_nonneg fun i _ =>
        Real.rpow_nonneg (ha i).le _) fun j _ => ?_
      rw [← he]
      exact Real.geom_mean_le_arith_mean_weighted Finset.univ (w j) a
        (fun i _ => mul_nonneg (hc i).le (sq_nonneg _)) (hw j) (fun i _ => (ha i).le)
    _ = L.det := (hs.det_eq_prod_eigenvalues hd).symm
    _ ≤ |L.det| := le_abs_self _

end CubeSections.BL

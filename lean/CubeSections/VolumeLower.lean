-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Volume
public import CubeSections.Convolution
public import CubeSections.GaussianSplit
@[expose] public section
noncomputable section
namespace CubeSections.Section
open Real MeasureTheory Endpoint
variable {N k : ℕ} (S : Section N k)

lemma density_const {i : Fin N} (h : S.ρ i = 0) (s : ℝ) :
    S.density s i = fun _ => S.density s i 0 := by
  have hz : col S.A.toEuclideanLin i = 0 := by
    have hv := (HeatSums.col_norm_sq S i).trans h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv)
  funext t
  unfold density profile
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have he : S.A.toEuclideanLin (put i x t) = S.A.toEuclideanLin (put i x 0) := by
    rw [put_decomp i x t, map_add, map_smul, ← show col S.A.toEuclideanLin i =
      S.A.toEuclideanLin (EuclideanSpace.single i 1) from rfl, hz, smul_zero, zero_add]
  simp only [Endpoint.weight, he]

theorem slope_comparison : S.SlopeComparison := by
  intro s hs i u hu
  rcases (S.ρ_nonneg i).eq_or_lt with h|h
  · rw [S.density_const h.symm s, edge]
    simp
  rw [← HeatSums.col_norm_sq S i]
  have hq : 0 < ‖col S.A.toEuclideanLin i‖^2/s := by
    rw [HeatSums.col_norm_sq]
    exact div_pos h hs
  exact Convolution.slope_of_split hq
    (fun _ hp => GaussianSplit.split _ hs i hq hp) hu.1 hu.2

/-- First lower bound of Proposition 2.1, for every proper nonzero section. -/
theorem volume_general : -(9/4)*√((k:ℝ)*S.δ) ≤ S.logVol - k*log (6/π) :=
  S.lower_general_of_slope S.slope_comparison

/-- Second lower bound of Proposition 2.1 for maximum squared normal projection at most 0.006. -/
theorem volume_small (hm : S.m ≤ 0.006) : -0.024*k < S.logVol - k*log (6/π) :=
  S.lower_small_of_slope hm S.slope_comparison

end CubeSections.Section

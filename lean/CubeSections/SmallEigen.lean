-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.VolumeUpper
public import CubeSections.Determinant
public import CubeSections.Removal
@[expose] public section
noncomputable section
namespace CubeSections
open MeasureTheory Set Matrix Real Finset Spectrum
open scoped NNReal ENNReal

namespace Removal

theorem midpoint : MidpointPrekopa := by
  intro n
  have h : (0:ℝ≥0) < 1/2 := by norm_num
  have hsum : (1/2:ℝ≥0)+1/2=1 := by norm_num
  simpa [Brunn.PrekopaLeindler] using Brunn.prekopaLeindler_space h h hsum n

theorem upper_volume (hBL : Published.GeometricBL) : UpperVolumeBound 0.264 := by
  intro N k hk hdim A hA hm coord
  let S : Section N k := ⟨hk,hdim,A,hA,coord⟩
  have h : S.m ≤ 0.02 := Finset.sup'_le _ _ fun i _ => hm i
  exact S.volume_upper hBL h

end Removal

namespace Section
variable {N k : ℕ} (S : Section N k)

structure SpectralMoments (C : ℝ) : Prop where
  second : |moment (middle univ S.eigen) S.eigen 2 - 9/25*S.δ| ≤ C * √S.m * S.δ
  fourth : moment (univ.filter fun i => S.eigen i ≤ 1) S.eigen 4 ≤ C * S.m * S.δ
  upperTail : ∑ i ∈ large univ S.eigen, S.eigen i ≤ C * S.m * S.δ

lemma small_card {C : ℝ} (h : S.SpectralMoments C) :
    ((small univ S.eigen).card:ℝ) ≤ 16*C*(S.m*S.δ) := by
  have hs : small univ S.eigen ⊆ univ.filter fun i => S.eigen i ≤ 1 := by
    intro i hi
    have he : S.eigen i < 1/6 := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, by linarith⟩
  exact (small_card_le_fourth_of_subset hs).trans
    ((mul_le_mul_of_nonneg_left h.fourth (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by ring))

theorem spectral_of_moments (hBL : Published.GeometricBL) {C V : ℝ}
    (hc : 0 ≤ C) (hm : S.m ≤ 1) (h : S.SpectralMoments C)
    (hv : |S.logVol - (k*log (6/π) - 3/10*S.δ)| ≤ V*S.scale) :
    S.SpectralEstimates C (Removal.delConst 0.264 (16*C) + V) := by
  have hv' : |Removal.volCorrection (Removal.matSectionVol S.A S.coord) (N-k) k -
      (-(0.3:ℝ)*S.δ)| ≤ V * (√S.m*S.δ) := by
    change |S.logVol - k*log (6/π) - (-(0.3:ℝ)*S.δ)| ≤ _
    rw [show S.logVol - k*log (6/π) - (-(0.3:ℝ)*S.δ) =
      S.logVol - (k*log (6/π) - 3/10*S.δ) by ring]
    exact hv
  refine ⟨h.second, h.fourth, h.upperTail, ?_⟩
  exact Removal.lowerTail_matrix Removal.midpoint S.hdim.le S.A S.rows S.coord
    S.cov_posDef (by norm_num : (0:ℝ) ≤ 0.264) (by positivity : 0 ≤ 16*C)
    (Removal.upper_volume hBL) S.ρ_le_m S.m_pos.le hm (show ∑ i, S.ρ i^2 = S.δ from rfl)
    (S.small_card h) hv'

end Section

theorem determinant_of_moments (hBL : Published.GeometricBL) {m₀ C : ℝ}
    (h₀ : m₀ < 1/2) (hc : 0 ≤ C) (hv : Volume m₀)
    (h : ∀ {N k : ℕ} (S : Section N k), S.m ≤ m₀ → S.SpectralMoments C) :
    Determinant m₀ := by
  obtain ⟨V,hV,he⟩ := hv
  have hb := add_nonneg (Removal.delConst_nonneg (by norm_num : (0:ℝ) ≤ 0.264)
    (by positivity : 0 ≤ 16*C)) hV
  exact determinant_of_spectral_estimates h₀ hc hb fun S hm =>
    S.spectral_of_moments hBL hc (by linarith) (h S hm) (he S hm)

end CubeSections

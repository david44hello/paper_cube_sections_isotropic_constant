-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.HeatSums
public import CubeSections.Unimodal
public import CubeSections.SmallSlope
@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace CubeSections

/-- Theorem 1.2 follows from the family estimate of Theorem 1.7.
The same constant controls all dimension pairs, sections and smoothing times. -/
theorem volume_of_marginal {m₀ : ℝ} (hm₀ : m₀ < 1/2) (h : Marginal m₀) :
    Volume m₀ := by
  obtain ⟨C, hc, hp⟩ := h
  refine ⟨Endpoint.volumeConst C, Endpoint.volumeConst_nonneg hc, ?_⟩
  intro N k S hm
  let : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (S.hk.trans S.hdim)
  refine Endpoint.volume_of_tilted S.A.toEuclideanLin (H := S.heatH)
    (J := S.heatJ) S.m_pos.le (by linarith : S.m ≤ 1)
    (HeatSums.col_norm_sq S) S.ρ_le_m (show ∑ i, S.ρ i^2 = S.δ from rfl) S.heatH_zero
    (by simp [Section.heatH]) (fun _ hs => S.heatH_deriv hs) S.heatH_infty
    (fun s _ => HeatSums.sum_edge S s) (fun _ hs => HeatSums.sum_deficit S hs)
    (fun _ hs => profile_antitone _ hs) hc ?_
  intro s hs p htest
  have ht := hp S hm p htest s hs.le
  simp only [Section.tilted, ite_eq_right hs.ne'] at ht
  exact ht

namespace Section
variable {N k : ℕ} (S : Section N k)

def density (s : ℝ) := Endpoint.profile S.A.toEuclideanLin s

def SlopeComparison : Prop := ∀ s, 0 < s → ∀ i, ∀ u ∈ Ioc (0:ℝ) 1,
    -deriv (S.density s i) u / u ≤ edge (S.density s i) * exp ((1-u^2)*(S.ρ i/s)/2)

theorem profile_facts (h : S.SlopeComparison) (s : ℝ) (hs : 0 < s) :
    Profiles S s (S.heatJ s) (S.density s) where
  smooth i := (Endpoint.profile_smooth _ _ i hs).of_le (by simp)
  norm i := Endpoint.profile_norm _ _ i hs
  pos i := Endpoint.profile_nonneg _ _ i 1
  bounds i := by
    refine ⟨neg_nonneg.mpr ?_, HeatSums.edge_le S s i⟩
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds (by norm_num : (0:ℝ) < 1))]
    exact (profile_antitone S.A.toEuclideanLin hs i).derivWithin_nonpos
  sum_edge := HeatSums.sum_edge S s
  sum_deficit := HeatSums.sum_deficit S hs
  slope := h s hs

theorem lower_general_of_slope (h : S.SlopeComparison) :
    -(9/4)*√((k:ℝ)*S.δ) ≤ S.logVol - k*log (6/π) :=
  S.volume_lower S.density (S.profile_facts h)

theorem lower_small_of_slope (hm : S.m ≤ 0.006) (h : S.SlopeComparison) :
    -0.024 * k < S.logVol - k*log (6/π) :=
  S.volume_lower_small hm S.density (S.profile_facts h)

end Section
end CubeSections

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.HeatLimit
public import CubeSections.Profiles
@[expose] public section
noncomputable section
namespace CubeSections.Section
open MeasureTheory Real Filter Set
open scoped Topology
variable {N k : ℕ} (S : Section N k)

def heatJ := HeatPeak.J (cube N) S.normalSq k
def heatH (s : ℝ) :=
  if s = 0 then S.logVol - k * log (6/π) else HeatPeak.H (cube N) S.normalSq k s

theorem cube_positive {N : ℕ} : 0 < volume.real (cube N) := by rw [cube_vol]; positivity

theorem mass_pos (s : ℝ) : 0 < HeatPeak.mass (cube N) S.normalSq s :=
  HeatPeak.mass_pos cube_compact cube_positive S.continuous_normalSq s

theorem heatH_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt S.heatH (k / (s + 1 / 3) - S.heatJ s) s := by
  apply (HeatPeak.hasDerivAt_H cube_compact cube_positive S.continuous_normalSq (k:ℝ) hs).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs] with t ht using ite_eq_right (ne_of_gt ht)

theorem heatH_infty : Tendsto S.heatH atTop (𝓝 0) := by
  apply (HeatPeak.tendsto_H_atTop cube_compact cube_positive S.continuous_normalSq (k:ℝ)).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht using (ite_eq_right ht.ne').symm

theorem heatH_positive_time {s : ℝ} (hs : 0 < s) :
    S.heatH s = 2 * log (S.scaledMass s) - 2 * N * log 2 + k * log (s+1/3) := by
  rw [heatH, ite_eq_right hs.ne', HeatPeak.H, cube_vol, scaledMass,
    Real.log_div (S.mass_pos s).ne' (by positivity), Real.log_pow,
    Real.log_div (S.mass_pos s).ne' (by positivity), Real.log_pow, Real.log_sqrt hs.le]
  ring

theorem heatH_zero : ContinuousWithinAt S.heatH (Ici 0) 0 := by
  apply continuousWithinAt_Ioi_iff_Ici.mp
  rw [ContinuousWithinAt, show S.heatH 0 = S.logVol - k * log (6/π) by simp [heatH]]
  have hv := S.vol_pos
  have hp : 0 < (2*π)^((k:ℝ)/2) * S.vol := by positivity
  have he : S.logVol - k * log (6/π) =
      2 * log ((2*π)^((k:ℝ)/2) * S.vol) - 2 * N * log 2 + k * log (0+1/3) := by
    rw [logVol, Real.log_div hv.ne' (by positivity), Real.log_pow,
      Nat.cast_sub S.hdim.le, Real.log_div (by norm_num) Real.pi_pos.ne',
      Real.log_mul (by positivity) hv.ne', Real.log_rpow (by positivity),
      Real.log_mul (by norm_num) Real.pi_pos.ne', zero_add, one_div, Real.log_inv,
      show (6:ℝ) = 2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [he]
  have hh : Tendsto (fun s : ℝ => log (s+1/3)) (𝓝[>] 0) (𝓝 (log (0+1/3))) :=
    ((show Continuous (fun x : ℝ => x + 1/3) by fun_prop).continuousWithinAt.tendsto).log
      (by norm_num)
  apply (((S.scaledMass_limit.log hp.ne').const_mul 2).sub_const (2 * N * log 2) |>.add
    (hh.const_mul (k:ℝ))).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs using (S.heatH_positive_time hs).symm

theorem volume_lower (g : ℝ → Fin N → ℝ → ℝ)
    (hp : ∀ s : ℝ, 0 < s → Profiles S s (S.heatJ s) (g s)) :
    -(9/4)*√((k:ℝ)*S.δ) ≤ S.logVol - k*log (6/π) :=
  lower_volume_of_profiles S S.heatH S.heatJ g S.heatH_zero (by simp [heatH])
    (fun _ hs => S.heatH_deriv hs) S.heatH_infty hp

end CubeSections.Section

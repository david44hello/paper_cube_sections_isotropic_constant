-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
@[expose] public section
noncomputable section
namespace CubeSections
open Real MeasureTheory Set Filter
open scoped Pointwise Topology

theorem cube_closed {d : ℕ} : IsClosed (cube d) := by
  simp only [cube, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

theorem cube_norm {d : ℕ} {x : E d} (hx : x ∈ cube d) : ‖x‖ ≤ √(d:ℝ) := by
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin d, (1:ℝ) := Finset.sum_le_sum fun i _ =>
      by nlinarith [abs_le.mp (show |x i| ≤ 1 from hx i)]
    _ = _ := by simp

theorem cube_compact {d : ℕ} : IsCompact (cube d) := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  exact ⟨cube_closed, (Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨√(d:ℝ), fun _ h => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact cube_norm h)⟩⟩

theorem cube_vol {d : ℕ} : volume.real (cube d) = (2:ℝ)^d := by
  let a : Fin d → ℝ := fun _ => -1
  let b : Fin d → ℝ := fun _ => 1
  have hab : a ≤ b := fun _ => by norm_num [a, b]
  have he : WithLp.toLp 2 ⁻¹' (cube d) = Icc a b := by
    ext x
    simp only [cube, mem_preimage, mem_ofPred_eq, abs_le,
      mem_Icc, Pi.le_def, forall_and, a, b]
  unfold Measure.real
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage cube_closed.measurableSet.nullMeasurableSet,
    he, Real.volume_Icc_pi_toReal hab]
  norm_num [a, b]

namespace Section
variable {N k : ℕ} (S : Section N k)

def slice (z : E N) : Set (E (N-k)) := {x | S.embed x + z ∈ cube N}
def sliceVol (z : E N) : ℝ := volume.real (S.slice z)

theorem slice_zero : S.slice 0 = S.K := by ext; simp [slice, K]
theorem sliceVol_zero : S.sliceVol 0 = S.vol := by rw [sliceVol, S.slice_zero, vol]

theorem slice_compact (z : E N) : IsCompact (S.slice z) := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨cube_closed.preimage (S.continuous_embed.add continuous_const),
    (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨√(N:ℝ)+‖z‖, ?_⟩⟩
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, ← S.embed_norm]
  calc
    _ = ‖S.embed x + z - z‖ := by rw [add_sub_cancel_right]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left (cube_norm hx) _)

theorem sliceVol_le_ball {z : E N} (hz : ∀ x, ‖S.embed x‖ ≤ ‖S.embed x + z‖) :
    S.sliceVol z ≤ volume.real (Metric.closedBall (0 : E (N-k)) √(N:ℝ)) := by
  refine measureReal_mono ?_ (isCompact_closedBall _ _).measure_lt_top.ne
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, ← S.embed_norm]
  exact (hz x).trans (cube_norm hx)

theorem slice_lower {z : E N} (hz : ‖z‖ < 1) :
    (1-‖z‖) • S.K ⊆ S.slice z := by
  rintro _ ⟨x, hx, rfl⟩ i
  have hzi : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  have hxi : |S.embed x i| ≤ 1 := hx i
  have he : S.embed ((1-‖z‖) • x) = (1-‖z‖) • S.embed x := by simp [embed]
  rw [he, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_pos (sub_pos.mpr hz)]
  nlinarith [mul_le_mul_of_nonneg_left hxi (sub_nonneg.mpr hz.le)]

theorem slice_upper (z : E N) : S.slice z ⊆ (1+‖z‖) • S.K := by
  intro x hx
  have hr : 0 < 1 + ‖z‖ := by positivity
  refine ⟨(1+‖z‖)⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' x⟩
  intro i
  have hzi : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  have hxi : |S.embed x i + z i| ≤ 1 := hx i
  have he : S.embed ((1+‖z‖)⁻¹ • x) = (1+‖z‖)⁻¹ • S.embed x := by simp [embed]
  rw [he, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr, inv_mul_le_iff₀ hr, mul_one]
  calc
    _ = |S.embed x i + z i - z i| := by rw [add_sub_cancel_right]
    _ ≤ _ := (abs_sub _ _).trans (add_le_add hxi hzi)

theorem scaled_volume {r : ℝ} (hr : 0 ≤ r) : volume.real (r • S.K) = r^(N-k) * S.vol := by
  unfold vol Measure.real
  rw [Measure.addHaar_smul_of_nonneg _ hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp [E]

/-- The two inclusions squeeze the volume on translated affine sections.
They avoid a separate almost-everywhere argument for cube boundaries. -/
theorem sliceVol_continuousAt : ContinuousAt S.sliceVol 0 := by
  have hl : Tendsto (fun z : E N => (1-‖z‖)^(N-k) * S.vol) (𝓝 0) (𝓝 S.vol) := by
    simpa using (show Continuous (fun z : E N => (1-‖z‖)^(N-k) * S.vol) by fun_prop).tendsto 0
  have hu : Tendsto (fun z : E N => (1+‖z‖)^(N-k) * S.vol) (𝓝 0) (𝓝 S.vol) := by
    simpa using (show Continuous (fun z : E N => (1+‖z‖)^(N-k) * S.vol) by fun_prop).tendsto 0
  rw [ContinuousAt, S.sliceVol_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [Metric.ball_mem_nhds (0:E N) zero_lt_one] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [← S.scaled_volume (sub_nonneg.mpr hz.le)]
    exact measureReal_mono (S.slice_lower hz) (S.slice_compact z).measure_lt_top.ne
  · filter_upwards with z
    rw [← S.scaled_volume (show 0 ≤ 1+‖z‖ by positivity)]
    exact measureReal_mono (S.slice_upper z) (S.compact.smul (1+‖z‖)).measure_lt_top.ne

end Section
end CubeSections

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Split
public import CubeSections.Slice
public import CubeSections.HeatPeak
@[expose] public section
noncomputable section
namespace CubeSections
open MeasureTheory Filter Real Set
open scoped Topology

def gaussian {k : ℕ} (y : E k) := Real.exp (-(1/2:ℝ)*‖y‖^2)

theorem gaussian_integral (k : ℕ) :
    (∫ y : E k, gaussian y) = (2*π) ^ ((k:ℝ)/2) := by
  unfold gaussian
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : (0:ℝ) < 1/2)]
  simp [E, mul_comm]

theorem gaussian_integrable (k : ℕ) : Integrable (gaussian : E k → ℝ) := by
  apply Integrable.of_integral_ne_zero
  rw [gaussian_integral]
  positivity

namespace Section
variable {N k : ℕ} (S : Section N k)

def normalSq (x : E N) : ℝ := ‖S.A.toEuclideanLin x‖^2

theorem continuous_normalSq : Continuous S.normalSq :=
  S.A.toEuclideanLin.continuous_of_finiteDimensional.norm.pow 2

theorem measurable_sliceVol : Measurable S.sliceVol := by
  let R := {p : E N × E (N-k) | S.embed p.2 + p.1 ∈ cube N}
  have hr : MeasurableSet R :=
    cube_closed.measurableSet.preimage ((S.continuous_embed.comp continuous_snd).add continuous_fst).measurable
  exact (measurable_measure_prodMk_left (ν := volume) hr).ennreal_toReal

theorem mass_eq_slice (s : ℝ) :
    HeatPeak.mass (cube N) S.normalSq s =
    ∫ y : E k, exp (-‖y‖^2 / (2*s)) * S.sliceVol (Split.lift S y) := by
  let F (x : E N) := exp (-S.normalSq x / (2*s))
  have hf : Continuous F := by
    unfold F
    have hc := S.continuous_normalSq
    fun_prop
  have hi : Integrable ((cube N).indicator F) :=
    (integrable_indicator_iff cube_closed.measurableSet).mpr
      (hf.continuousOn.integrableOn_compact cube_compact)
  change (∫ x in cube N, F x) = _
  rw [← integral_indicator cube_closed.measurableSet, Split.integral_join_fubini S _ hi]
  apply integral_congr_ae
  filter_upwards with y
  have he (x : E (N-k)) : (cube N).indicator F (Split.join S x y) =
      (S.slice (Split.lift S y)).indicator (fun _ => exp (-‖y‖^2 / (2*s))) x := by
    by_cases h : Split.join S x y ∈ cube N
    · rw [indicator_of_mem h, indicator_of_mem (show x ∈ S.slice (Split.lift S y) from h)]
      simp [F, normalSq, Split.A_join]
    · rw [indicator_of_notMem h, indicator_of_notMem (show x ∉ S.slice (Split.lift S y) from h)]
  simp only [he]
  rw [integral_indicator (S.slice_compact _).measurableSet, setIntegral_const, smul_eq_mul,
    sliceVol, mul_comm]

def scaledMass (s : ℝ) := HeatPeak.mass (cube N) S.normalSq s / (√s)^k

theorem scaledMass_eq (s : ℝ) (hs : 0 < s) :
    S.scaledMass s = ∫ y : E k, gaussian y * S.sliceVol (Split.lift S (√s • y)) := by
  let f (y : E k) := exp (-‖y‖^2 / (2*s)) * S.sliceVol (Split.lift S y)
  have h := Measure.integral_comp_smul_of_nonneg volume f (√s) (hR := sqrt_nonneg _)
  rw [finrank_euclideanSpace_fin, smul_eq_mul, ← div_eq_inv_mul] at h
  rw [scaledMass, S.mass_eq_slice]
  refine h.symm.trans ?_
  apply integral_congr_ae
  filter_upwards with y
  unfold f gaussian
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, sq_sqrt hs.le]
  congr 2
  field_simp

set_option maxHeartbeats 800000 in
theorem scaledMass_limit :
    Tendsto S.scaledMass (𝓝[>] (0:ℝ)) (𝓝 ((2*π)^((k:ℝ)/2) * S.vol)) := by
  let f (s : ℝ) (y : E k) := gaussian y * S.sliceVol (Split.lift S (√s • y))
  let C := volume.real (Metric.closedBall (0 : E (N-k)) √(N:ℝ))
  have hf (s : ℝ) : Measurable (f s) := by
    have hl := Split.continuous_lift S
    have hg : Continuous (gaussian : E k → ℝ) := by unfold gaussian; fun_prop
    have hm : Continuous (fun y : E k => √s • y) := by fun_prop
    exact hg.measurable.mul (S.measurable_sliceVol.comp (hl.comp hm).measurable)
  have hb (s : ℝ) (y : E k) : ‖f s y‖ ≤ gaussian y * C := by
    have hg : 0 ≤ gaussian y := (exp_pos _).le
    have hpos (z : E N) : 0 ≤ S.sliceVol z := measureReal_nonneg
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg (hpos _))]
    refine mul_le_mul_of_nonneg_left (S.sliceVol_le_ball ?_) hg
    intro x
    rw [S.embed_norm]
    exact Split.norm_le_norm_join S x (√s • y)
  have ht (y : E k) : Tendsto (fun s => f s y) (𝓝[>] (0:ℝ)) (𝓝 (gaussian y * S.vol)) := by
    have hl := Split.continuous_lift S
    have ht : Tendsto (fun s : ℝ => Split.lift S (√s • y)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ => Split.lift S (√s • y)) := by fun_prop
      simpa [Split.lift] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    rw [← S.sliceVol_zero]
    exact tendsto_const_nhds.mul (S.sliceVol_continuousAt.tendsto.comp ht)
  have he : S.scaledMass =ᶠ[𝓝[>] 0] fun s => ∫ y, f s y := by
    filter_upwards [self_mem_nhdsWithin] with s hs using S.scaledMass_eq s hs
  rw [← gaussian_integral k, ← integral_mul_const]
  exact (tendsto_integral_filter_of_dominated_convergence (fun y => gaussian y * C)
    (Eventually.of_forall fun s => (hf s).aestronglyMeasurable)
    (Eventually.of_forall fun s => Eventually.of_forall (hb s))
    ((gaussian_integrable k).mul_const C) (Eventually.of_forall ht)).congr' he.symm

end Section
end CubeSections

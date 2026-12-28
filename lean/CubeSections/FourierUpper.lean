-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import CubeSections.Geometry
public import CubeSections.Slice
public import CubeSections.Split

@[expose] public section
noncomputable section
namespace CubeSections.FourierUpper

open MeasureTheory Real Set
open scoped FourierTransform RealInnerProductSpace

variable {N k : ℕ} (S : Section N k)

/-- The columns used in the sinc product, as in `SecondBL.col`. -/
def col (i : Fin N) : E k := S.A.toEuclideanLin (EuclideanSpace.single i 1)

theorem inner_col (i : Fin N) (y : E k) :
    ⟪col S i, y⟫ = Split.lift S y i := by
  rw [col, ← Split.inner_lift, EuclideanSpace.inner_single_left, map_one, one_mul]

private abbrev side : Measure ℝ := volume.restrict (Icc (-1) 1)

private lemma cube_map (n : ℕ) :
    (Measure.pi (fun _ : Fin n => side)).map (WithLp.toLp 2) =
      volume.restrict (cube n) := by
  have h := (PiLp.volume_preserving_toLp (Fin n)).restrict_preimage cube_closed.measurableSet
  have he : WithLp.toLp 2 ⁻¹' (cube n) =
      univ.pi (fun _ : Fin n => Icc (-1 : ℝ) 1) := by
    ext y
    simp only [mem_preimage, cube, mem_ofPred_eq, mem_univ_pi, mem_Icc, abs_le]
  rw [he, volume_pi, Measure.restrict_pi_pi] at h
  exact h.map_eq

private lemma charFun_side (t : ℝ) :
    charFun side t = 2 * (sinc t : ℂ) := by
  change (∫ x : ℝ, Complex.exp (↑(t*x) * Complex.I) ∂side) = _
  rw [show side = volume.restrict (Ioc (-1 : ℝ) 1) from restrict_Ioc_eq_restrict_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  by_cases ht : t = 0
  · simp [ht]
    norm_num
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => Complex.exp (↑x * Complex.I)) ht,
    mul_neg, mul_one, integral_exp_mul_I_eq_sinc, Complex.real_smul, Complex.ofReal_inv]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  field_simp

/-- Characteristic function of unnormalized volume on the cube. -/
theorem charFun_cube (t : E N) :
    charFun (volume.restrict (cube N)) t = ↑((2:ℝ)^N * ∏ i, sinc (t i)) := by
  rw [← cube_map, charFun_pi (E := fun _ : Fin N => ℝ)]
  simp only [charFun_side, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_prod]

/-- Unnormalized mass of a fiber of the row map. -/
def density (y : E k) : ℝ := S.sliceVol (Split.lift S y)

@[simp] theorem density_zero : density S 0 = S.vol := by
  rw [density, Split.lift, map_zero, S.sliceVol_zero]

theorem continuousAt_density : ContinuousAt (density S) 0 := by
  have h : ContinuousAt S.sliceVol (Split.lift S 0) := by
    rw [Split.lift, map_zero]
    exact S.sliceVol_continuousAt
  exact h.comp (Split.continuous_lift S).continuousAt

private lemma integral_fiber {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (F : E k → B) (y : E k) :
    (∫ x : E (N-k), (cube N).indicator (fun z => F (S.A.toEuclideanLin z)) (Split.join S x y)) =
      density S y • F y := by
  have he (x : E (N-k)) :
      (cube N).indicator (fun z => F (S.A.toEuclideanLin z)) (Split.join S x y) =
        (S.slice (Split.lift S y)).indicator (fun _ => F y) x := by
    by_cases h : Split.join S x y ∈ cube N
    · rw [indicator_of_mem h, indicator_of_mem (show x ∈ S.slice (Split.lift S y) from h),
        Split.A_join]
    · rw [indicator_of_notMem h, indicator_of_notMem (show x ∉ S.slice (Split.lift S y) from h)]
  simp only [he]
  rw [integral_indicator (S.slice_compact _).measurableSet, setIntegral_const]
  rfl

theorem integral_density : (∫ y, density S y) = (2:ℝ)^N := by
  have hi : Integrable ((cube N).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff cube_closed.measurableSet).mpr
      (continuous_const.continuousOn.integrableOn_compact cube_compact)
  have h := Split.integral_join_fubini S _ hi
  rw [integral_indicator cube_closed.measurableSet, setIntegral_const, cube_vol,
    smul_eq_mul, mul_one] at h
  refine Eq.trans ?_ h.symm
  apply integral_congr_ae
  filter_upwards with y
  simpa only [smul_eq_mul, mul_one] using (integral_fiber S (fun _ => (1:ℝ)) y).symm

theorem integrable_density : Integrable (density S) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_density]
  positivity

/-- Complex test functions of the row map integrate against the actual slice volumes.
This is the complex version of the split Fubini calculation. -/
theorem integral_cube_comp (F : E k → ℂ) (hF : Continuous F) :
    (∫ z in cube N, F (S.A.toEuclideanLin z)) = ∫ y, density S y • F y := by
  let g := (cube N).indicator (fun z => F (S.A.toEuclideanLin z))
  have hg : Integrable g :=
    (integrable_indicator_iff cube_closed.measurableSet).mpr
      ((hF.comp S.A.toEuclideanLin.continuous_of_finiteDimensional).continuousOn.integrableOn_compact
        cube_compact)
  have hi := ((Split.measurePreserving_join S).integrable_comp_emb
    (Split.measurableEmbedding_join S) (g := g)).mpr hg
  rw [← integral_indicator cube_closed.measurableSet,
    ← (Split.measurePreserving_join S).integral_comp (Split.measurableEmbedding_join S) g]
  refine (integral_prod_symm _ hi).trans ?_
  exact integral_congr_ae (Filter.Eventually.of_forall (integral_fiber S F))

/-- Mathlib uses ordinary frequency, so the argument of the sinc product is scaled by 2π. -/
theorem fourier_density :
    𝓕 (fun y => (density S y : ℂ)) =
      fun w : E k => ↑((2:ℝ)^N * ∏ i, sinc ⟪col S i, (2*π) • w⟫) := by
  funext w
  let t := (-2*π) • w
  calc
    _ = ∫ y, density S y • Complex.exp (↑⟪y, t⟫ * Complex.I) := by
      rw [Real.fourier_eq']
      apply integral_congr_ae
      filter_upwards with y
      rw [show ⟪y, t⟫ = -2*π*⟪y, w⟫ from real_inner_smul_right _ _ _,
        smul_eq_mul, Complex.real_smul, mul_comm]
    _ = charFun (volume.restrict (cube N)) (Split.lift S t) := by
      rw [← integral_cube_comp S (fun y => Complex.exp (↑⟪y, t⟫ * Complex.I)) (by fun_prop),
        charFun_apply]
      simp_rw [Split.inner_lift]
    _ = _ := by
      rw [charFun_cube]
      simp only [← inner_col, t, real_inner_smul_right, neg_mul, sinc_neg]

/-- Fourier inversion at the central fiber in angular frequency. -/
theorem vol_div_pow_eq_integral_sinc
    (hint : Integrable (fun y : E k => ∏ i, sinc ⟪col S i, y⟫)) :
    S.vol / (2:ℝ)^N = (2*π)^(-(k:ℝ)) * ∫ y : E k, ∏ i, sinc ⟪col S i, y⟫ := by
  let φ := fun y : E k => ∏ i, sinc ⟪col S i, y⟫
  have hφ : Integrable (fun w : E k => φ ((2*π) • w)) :=
    hint.comp_smul (by positivity)
  have hft : Integrable (𝓕 (fun y => (density S y : ℂ))) := by
    rw [fourier_density]
    exact (hφ.const_mul ((2:ℝ)^N)).ofReal
  have hc : ContinuousAt (fun y => (density S y : ℂ)) 0 :=
    Complex.continuous_ofReal.continuousAt.comp (continuousAt_density S)
  have hi := (integrable_density S).ofReal.fourierInv_fourier_eq hft hc
  rw [fourier_density, Real.fourierInv_eq'] at hi
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul, density_zero, integral_complex_ofReal, Complex.ofReal_inj] at hi
  change (∫ w : E k, (2:ℝ)^N * φ ((2*π) • w)) = S.vol at hi
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume φ (2*π)
    (hR := by positivity), finrank_euclideanSpace_fin, smul_eq_mul] at hi
  rw [← hi, Real.rpow_neg (by positivity : 0 ≤ 2*π), Real.rpow_natCast,
    mul_div_cancel_left₀ _ (by positivity : (2:ℝ)^N ≠ 0)]

/-- The Fourier bound for the actual section volume. Zero columns contribute sinc 0 = 1. -/
theorem vol_div_pow_le_integral_abs_sinc
    (hint : Integrable (fun y : E k => ∏ i, |sinc ⟪col S i, y⟫|)) :
    S.vol / (2:ℝ)^N ≤ (2*π)^(-(k:ℝ)) * ∫ y : E k, ∏ i, |sinc ⟪col S i, y⟫| := by
  have hs : Integrable (fun y : E k => ∏ i, sinc ⟪col S i, y⟫) := by
    apply (integrable_norm_iff (Continuous.aestronglyMeasurable (by fun_prop))).mp
    simpa only [Real.norm_eq_abs, Finset.abs_prod] using hint
  rw [vol_div_pow_eq_integral_sinc S hs]
  refine mul_le_mul_of_nonneg_left (integral_mono hs hint ?_) (by positivity)
  intro y
  simpa only [Finset.abs_prod] using le_abs_self (∏ i, sinc ⟪col S i, y⟫)

end CubeSections.FourierUpper

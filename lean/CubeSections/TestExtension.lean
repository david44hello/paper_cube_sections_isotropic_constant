-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.TangentIntegral
@[expose] public section
noncomputable section
open MeasureTheory Set Matrix Filter
open scoped Matrix Topology ContDiff
namespace CubeSections

/-- Extend a C¹ test on the closed interval by its two tangent lines.
The global exterior values do not enter any section expectation. -/
theorem extend_interval {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc (-1) 1)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ EqOn g f (Icc (-1) 1) ∧
      ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt g (derivWithin f (Icc (-1) 1) x) x := by
  let I := Icc (-1:ℝ) 1
  let clamp (t : ℝ) := max (-1) (min 1 t)
  have hcl : ∀ t, clamp t ∈ I :=
    fun _ => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have heq (t : ℝ) (ht : t ∈ I) : clamp t = t :=
    by unfold clamp; rw [min_eq_right ht.2, max_eq_right ht.1]
  let h (t : ℝ) := derivWithin f I (clamp t)
  obtain ⟨hd,hc⟩ := (contDiffOn_one_iff_derivWithin
    (uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<1))).mp hf
  have hh : Continuous h :=
    hc.comp_continuous (by unfold clamp; fun_prop) hcl
  let g (t : ℝ) := (∫ u in (-1:ℝ)..t, h u) + f (-1)
  have hder (t : ℝ) : HasDerivAt g (h t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable _ _)
      hh.aestronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt).add_const _
  refine ⟨g, contDiff_one_iff_deriv.mpr ⟨fun x => (hder x).differentiableAt,
    (show deriv g = h from funext fun x => (hder x).deriv).symm ▸ hh⟩, ?_, ?_⟩
  · intro t ht
    have hg : (∫ u in (-1:ℝ)..t, h u) = f t - f (-1) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hf.continuousOn.mono (Icc_subset_Icc_right ht.2)) ?_ (hh.intervalIntegrable _ _)
      intro u hu
      have hu' : u ∈ Ioo (-1:ℝ) 1 := ⟨hu.1, hu.2.trans_le ht.2⟩
      rw [show h u = derivWithin f I u by unfold h; rw [heq u (Ioo_subset_Icc_self hu')]]
      exact (hd u (Ioo_subset_Icc_self hu')).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hu'.1 hu'.2)
    unfold g
    rw [hg, sub_add_cancel]
  · intro t ht
    simpa only [h, heq t ht] using hder t

namespace COne
open Tangent
variable {N k : ℕ} {A : Matrix (Fin k) (Fin N) ℝ} {x : Fin N → ℝ}
variable {v : (Fin N → ℝ) → Fin N → ℝ}

theorem field_c1 (h : IsUnit (U A (weight x))) (hv : ContDiffAt ℝ 1 v x) :
    ContDiffAt ℝ 1 (field A v) x := by
  apply contDiffAt_pi.mpr
  intro i
  simp only [field, mulVec, dotProduct]
  exact ContDiffAt.sum fun j _ => ((smooth_entry (smooth_B h) i j).of_le (by simp)).mul
    (contDiffAt_pi.mp hv j)

theorem cutoff_c1 {χ : ℝ → ℝ} {b : ℝ} (hc : ContDiff ℝ 1 χ) (hχ : ∀ t ≤ b, χ t = 0)
    (hv : ∀ y, IsUnit (U A (weight y)) → ContDiffAt ℝ 1 v y) :
    ContDiff ℝ 1 (cutField A χ v) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : (U A (weight y)).det = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (cutField_singular hχ hy v)
  have hu := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hy)
  have he := hc.contDiffAt.comp y (((smooth_det_U A y).of_le (by simp)).log hy)
  exact (he.smul (field_c1 hu (hv y hu))).congr_of_eventuallyEq (cutField_nonsingular hu χ v)

theorem coordDiv_cutField (h : IsUnit (U A (weight x)))
    {χ : ℝ → ℝ} {dχ : ℝ} (hχ : HasDerivAt χ dχ (Real.log (U A (weight x)).det))
    (hv : ContDiffAt ℝ 1 v x) :
    coordDiv (cutField A χ v) x =
      χ (Real.log (U A (weight x)).det) * coordDiv (field A v) x -
      2 * dχ * ((L A (weight x) *ᵥ x) ⬝ᵥ field A v x) := by
  rw [coordDiv_congr (cutField_nonsingular h χ v)]
  apply coordDiv_cut h hχ
  intro i
  have hi : DifferentiableAt ℝ (coordLine x i) 0 := by unfold coordLine; fun_prop
  have hf := (contDiffAt_pi.mp (field_c1 h hv) i).differentiableAt (by simp)
  exact DifferentiableAt.comp (g := fun y => field A v y i) 0 (by simpa only [coordLine_zero] using hf) hi

theorem integral_cut (S : Section N k) {χ : ℝ → ℝ} {b : ℝ} (hc : ContDiff ℝ 1 χ)
    (hχ : ∀ t ≤ b, χ t = 0)
    (hv : ∀ x, IsUnit (U S.A (weight x)) → ContDiffAt ℝ 1 v x) :
    (∫ z, coordDiv (cutField S.A χ v) (S.X z) ∂S.law) = 0 := by
  let F := fun u => S.Qᵀ *ᵥ cutField S.A χ v (S.Q *ᵥ u)
  have hc' := cutoff_c1 hc hχ hv
  have hF : ContDiff ℝ 1 F :=
    S.Qᵀ.mulVecLin.toContinuousLinearMap.contDiff.comp (hc'.comp S.Q.mulVecLin.toContinuousLinearMap.contDiff)
  let H (i : Fin N) : (Fin (N-k) → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp S.Q.mulVecLin.toContinuousLinearMap
  have hz (x : Fin (N-k) → ℝ) (i : Fin N) (hi : |H i x| = 1) : H i (F x) = 0 := by
    have h := cutField_normal_flux S.Q_projection χ v (x := S.Q *ᵥ x) (i := i) hi
    rw [dotProduct_comm, dotProduct_transpose_mulVec, dotProduct_comm, dotProduct_single_one] at h
    exact h
  have hd := Divergence.integral_coordDiv_slabs H (Divergence.bounded_cube_preimage S.Q_orth) hF hz
  have he (z : E (N-k)) : coordDiv (cutField S.A χ v) (S.X z) = coordDiv F z.ofLp := by
    rw [← S.Q_apply]
    exact (coordDiv_section S.Q_projection (hc'.contDiffAt.differentiableAt (by simp))
      (Eventually.of_forall (cutField_tangent S.A χ v))).symm
  simp_rw [he]
  rw [S.law_eq_region (coordDiv F)]
  exact (congrArg (fun r => r/S.vol) hd).trans (zero_div _)

open Cutoff

theorem integral_div_of_test (S : Section N k) {D R : E (N-k) → ℝ}
    (hv : ∀ x, IsUnit (U S.A (weight x)) → ContDiffAt ℝ 1 v x)
    (hd : Integrable D S.law) (hr : Integrable R S.law)
    (he : ∀ᵐ z ∂S.law, coordDiv (field S.A v) (S.X z) = D z)
    (hm : ∀ᵐ z ∂S.law, cross S.A v (S.X z) = R z) :
    (∫ z, D z ∂S.law) = 0 := by
  let t := fun z => logDet S.A (S.X z)
  have ht : Measurable t := (measurable_logDet S.A).comp S.measurable_X
  have hl := tendsto_integral_χ ht hd
  have hu := (tendsto_integral_deriv_χ ht hr).const_mul 2
  rw [mul_zero] at hu
  refine tendsto_nhds_unique (hl.congr ?_) hu
  intro j
  have hi : Integrable (fun z => χ j (t z) * D z) S.law := by
    refine hd.norm.mono' ((((smooth_χ j).continuous.measurable.comp ht).aestronglyMeasurable.mul hd.1)) ?_
    filter_upwards with z
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (χ_nonneg j _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ_le_one j _)
  obtain ⟨C,hC⟩ := deriv_χ_bounded
  have hj : Integrable (fun z => deriv (χ j) (t z) * R z) S.law := by
    refine (hr.norm.const_mul C).mono'
      ((((smooth_χ j).continuous_deriv (by simp)).measurable.comp ht).aestronglyMeasurable.mul hr.1) ?_
    filter_upwards with z
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _)
  have hz := integral_cut S ((smooth_χ j).of_le (by simp)) (χ_zero j) hv
  have hpt : (fun z => coordDiv (cutField S.A (χ j) v) (S.X z)) =ᵐ[S.law]
      (fun z => χ j (t z) * D z - 2 * (deriv (χ j) (t z) * R z)) := by
    filter_upwards [S.ae_open, he, hm] with z hx hz hrz
    have h := (open_cube_posDef S.rows hx).isUnit
    rw [COne.coordDiv_cutField h (hasDerivAt_χ j _) (hv _ h), hz, ← hrz, ← mul_assoc]
    rfl
  rw [integral_congr_ae hpt, integral_sub hi (hj.const_mul 2), integral_const_mul] at hz
  exact sub_eq_zero.mp hz

end COne
end CubeSections

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import CubeSections.Geometry
@[expose] public section
noncomputable section
namespace CubeSections.MarginalDensity

open MeasureTheory Set
open scoped Matrix ENNReal

/-! Scalar coordinate densities for Corollary 6.1. We take the Radon–Nikodym
derivative against Lebesgue measure on the interval. The factor two converts
this to a density relative to the uniform probability used by `mean`. -/

abbrev I := Icc (-1 : ℝ) 1
abbrev ν : Measure ℝ := volume.restrict I

theorem interval_neg : ν.map Neg.neg = ν := by
  have hI : Neg.neg ⁻¹' I = I := by
    ext t
    simp only [I, mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have h := measurableEmbedding_neg.restrict_map (volume : Measure ℝ) I
  rw [Measure.map_neg_eq_self, hI] at h
  exact h.symm

/-- Reflection preserves the derivative almost everywhere when both measures
are invariant. The denominator is kept outside the pushforward. -/
theorem density_of_symmetric (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hac : μ ≪ ν) (hsym : μ.map Neg.neg = μ) {D : ℝ} (hD : 0 ≤ D) :
    ∃ f : ℝ → ℝ, IntegrableOn f I ∧ (∀ᵐ t ∂ν, f (-t) = f t) ∧
      (∀ᵐ t ∂ν, 0 ≤ f t) ∧ ∀ g : ℝ → ℝ,
        (∫ t, g t ∂μ) / D = mean (fun t => f t * g t) := by
  refine ⟨fun t => (2 / D) * (μ.rnDeriv ν t).toReal,
    Measure.integrable_toReal_rnDeriv.const_mul _, ?_, ?_, ?_⟩
  · have h := measurableEmbedding_neg.rnDeriv_map μ ν
    rw [hsym, interval_neg] at h
    filter_upwards [h] with t ht
    simp only [ht]
  · exact Filter.Eventually.of_forall fun t => mul_nonneg (by positivity) ENNReal.toReal_nonneg
  · intro g
    rw [mean, intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_toReal_rnDeriv_mul hac]
    ring

variable {d : ℕ}

/-- Projecting an absolutely continuous law supported over the interval
along a surjective functional produces an absolutely continuous marginal. -/
theorem map_ac (L : E d →ₗ[ℝ] ℝ) (hs : Function.Surjective L)
    {μ : Measure (E d)} (hac : μ ≪ volume) (hI : ∀ᵐ x ∂μ, L x ∈ I) :
    μ.map L ≪ ν := by
  have hm := L.continuous_of_finiteDimensional.measurable
  have h := hac.map hm
  obtain ⟨c, _, hc⟩ := L.exists_map_addHaar_eq_smul_addHaar volume volume hs
  rw [hc] at h
  have ha : μ.map L ≪ (volume : Measure ℝ) := h.trans Measure.smul_absolutelyContinuous
  have he : ∀ᵐ t ∂μ.map L, t ∈ I := (ae_map_iff hm.aemeasurable measurableSet_Icc).2 hI
  have h' := ha.restrict I
  rw [Measure.restrict_eq_self_of_ae_mem he] at h'
  exact h'

theorem weighted_neg {C : Set (E d)} (hC : Neg.neg ⁻¹' C = C)
    {w : E d → ℝ} (hw : Function.Even w) :
    ((volume.restrict C).withDensity (fun x => ENNReal.ofReal (w x))).map Neg.neg =
      (volume.restrict C).withDensity (fun x => ENNReal.ofReal (w x)) := by
  have h := measurableEmbedding_neg.restrict_map (volume : Measure (E d)) C
  rw [Measure.map_neg_eq_self, hC] at h
  ext s hs
  rw [measurableEmbedding_neg.map_apply, withDensity_apply _ (measurable_neg hs),
    withDensity_apply _ hs]
  have h' := measurableEmbedding_neg.restrict_map (volume.restrict C) s
  rw [← h] at h'
  rw [h', measurableEmbedding_neg.lintegral_map]
  simp only [hw _]

/-- This covers both the uniform law on a section and the Gaussian tilt
on the whole cube, using the same normalization as their defining integrals. -/
theorem weighted_density {C : Set (E d)} (hc : IsCompact C)
    (hne : Neg.neg ⁻¹' C = C) (L : E d →ₗ[ℝ] ℝ) (hs : Function.Surjective L)
    (hL : MapsTo L C I) {w : E d → ℝ} (hw : Continuous w)
    (he : Function.Even w) (hp : ∀ x, 0 ≤ w x) {D : ℝ} (hD : 0 ≤ D) :
    ∃ f : ℝ → ℝ, IntegrableOn f I ∧ (∀ᵐ t ∂ν, f (-t) = f t) ∧
      (∀ᵐ t ∂ν, 0 ≤ f t) ∧ ∀ g : ℝ → ℝ, ContinuousOn g I →
        (∫ x in C, w x * g (L x)) / D = mean (fun t => f t * g t) := by
  let μ := (volume.restrict C).withDensity (fun x => ENNReal.ofReal (w x))
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_withDensity_ofReal (hw.continuousOn.integrableOn_compact hc).2
  have ha : μ ≪ volume.restrict C := withDensity_absolutelyContinuous _ _
  have hm := L.continuous_of_finiteDimensional.measurable
  have hmap : μ.map L ≪ ν := by
    apply map_ac L hs (ha.trans Measure.absolutelyContinuous_restrict)
    exact ha.ae_le ((ae_restrict_mem hc.measurableSet).mono fun _ hx => hL hx)
  have hsym : (μ.map L).map Neg.neg = μ.map L := by
    have hneg : μ.map Neg.neg = μ := weighted_neg hne he
    rw [Measure.map_map measurable_neg hm,
      show Neg.neg ∘ L = L ∘ Neg.neg from funext fun x => (map_neg L x).symm,
      ← Measure.map_map hm measurable_neg, hneg]
  obtain ⟨f, hi, hev, hpos, hpair⟩ := density_of_symmetric _ hmap hsym hD
  refine ⟨f, hi, hev, hpos, fun g hg => ?_⟩
  have hgm : AEStronglyMeasurable g (μ.map L) :=
    (hg.integrableOn_compact isCompact_Icc).1.mono_ac hmap
  rw [← hpair g, integral_map hm.aemeasurable hgm]
  unfold μ
  rw [integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]

variable {N k : ℕ} (S : Section N k)

/-- A coordinate restricted to the kernel in the orthonormal chart of `S`. -/
def sectionCoord (i : Fin N) : E (N-k) →ₗ[ℝ] ℝ where
  toFun x := S.embed x i
  map_add' x y := by simp [Section.embed]
  map_smul' a x := by simp [Section.embed]

/-- Column `i` of the complementary projection belongs to the kernel and
has coordinate `1 - ρᵢ`. Thus only this coordinate needs to be nondegenerate. -/
theorem sectionCoord_surjective (i : Fin N) (hi : S.ρ i < 1) :
    Function.Surjective (sectionCoord S i) := by
  have hA : S.A * (1 - S.P) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Section.P, ← Matrix.mul_assoc, S.rows,
      Matrix.one_mul, sub_self]
  let v : E N := WithLp.toLp 2 ((1 - S.P).col i)
  have hv : v ∈ LinearMap.ker S.A.toEuclideanLin := by
    change WithLp.toLp 2 (S.A *ᵥ (1 - S.P).col i) = (0 : E k)
    rw [← Matrix.col_mul_eq_mulVec_col, hA]
    rfl
  obtain ⟨x, hx⟩ := S.coord.surjective ⟨v, hv⟩
  have hx' : sectionCoord S i x = 1 - S.ρ i := by
    change (S.coord x).val i = _
    rw [hx]
    change (1 - S.P) i i = 1 - S.P i i
    simp
  intro t
  refine ⟨(t / (1 - S.ρ i)) • x, ?_⟩
  rw [map_smul, hx', smul_eq_mul, div_mul_cancel₀ _ (sub_pos.mpr hi).ne']

theorem density_zero (i : Fin N) (hi : S.ρ i < 1) :
    ∃ f : ℝ → ℝ, IntegrableOn f I ∧ (∀ᵐ t ∂ν, f (-t) = f t) ∧
      (∀ᵐ t ∂ν, 0 ≤ f t) ∧ ∀ g : ℝ → ℝ, ContinuousOn g I →
        S.tilted 0 (fun x => g (x i)) = mean (fun t => f t * g t) := by
  have hne : Neg.neg ⁻¹' S.K = S.K := by
    ext x
    simp [Section.K, Section.embed, cube]
  have hL : MapsTo (sectionCoord S i) S.K I := fun _ hx => abs_le.mp (hx i)
  obtain ⟨f, hf, he, hp, h⟩ := weighted_density S.compact hne (sectionCoord S i)
    (sectionCoord_surjective S i hi) hL (w := fun _ => 1) continuous_const
    (fun _ => rfl) (fun _ => zero_le_one) S.vol_pos.le
  refine ⟨f, hf, he, hp, fun g hg => ?_⟩
  rw [Section.tilted, ite_eq_left rfl]
  specialize h g hg
  simp only [one_mul] at h
  exact h

private theorem cube_compact (N : ℕ) : IsCompact (cube N) := by
  have h : cube N = WithLp.toLp 2 '' Icc (fun _ : Fin N => (-1 : ℝ)) (fun _ => 1) := by
    ext x
    constructor
    · intro hx
      exact ⟨x.ofLp, ⟨fun i => (abs_le.mp (hx i)).1, fun i => (abs_le.mp (hx i)).2⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact abs_le.mpr ⟨hy.1 i, hy.2 i⟩
  rw [h]
  exact isCompact_Icc.image
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap.continuous_of_finiteDimensional

/-- Away from zero, no restriction on the projection lengths is needed. -/
theorem density_nonzero {s : ℝ} (hs : s ≠ 0) (i : Fin N) :
    ∃ f : ℝ → ℝ, IntegrableOn f I ∧ (∀ᵐ t ∂ν, f (-t) = f t) ∧
      (∀ᵐ t ∂ν, 0 ≤ f t) ∧ ∀ g : ℝ → ℝ, ContinuousOn g I →
        S.tilted s (fun x => g (x i)) = mean (fun t => f t * g t) := by
  let L : E N →ₗ[ℝ] ℝ := (EuclideanSpace.proj i).toLinearMap
  have hsL : Function.Surjective L := by
    intro t
    refine ⟨EuclideanSpace.single i t, ?_⟩
    change (EuclideanSpace.single i t : E N) i = t
    simp
  have hL : MapsTo L (cube N) I := fun _ hx => abs_le.mp (hx i)
  have hne : Neg.neg ⁻¹' cube N = cube N := by ext x; simp [cube]
  have hw : Continuous (S.weight s) := by
    have hA := S.A.toEuclideanLin.continuous_of_finiteDimensional
    unfold Section.weight
    fun_prop
  have he : Function.Even (S.weight s) := by
    intro x
    simp [Section.weight]
  have hp (x : E N) : 0 ≤ S.weight s x := (Real.exp_pos _).le
  have hD : 0 ≤ ∫ x in cube N, S.weight s x := integral_nonneg hp
  simp only [Section.tilted, ite_eq_right hs]
  exact weighted_density (cube_compact N) hne L hsL hL hw he hp hD

/-- Corollary 6.1, existence of the scalar density with respect to uniform
probability on `[-1,1]`, including the section law at zero. -/
theorem exists_marginal_density (hm : S.m < 1/2) {s : ℝ} (hs : 0 ≤ s) (i : Fin N) :
    ∃ f : ℝ → ℝ, IntegrableOn f (Icc (-1) 1) ∧
      (∀ᵐ t ∂volume.restrict (Icc (-1) 1), f (-t) = f t) ∧
      (∀ᵐ t ∂volume.restrict (Icc (-1) 1), 0 ≤ f t) ∧
      ∀ g : ℝ → ℝ, ContinuousOn g (Icc (-1) 1) →
        S.tilted s (fun x => g (x i)) = mean (fun t => f t * g t) := by
  rcases hs.eq_or_lt with rfl | h
  · exact density_zero S i ((S.ρ_le_m i).trans_lt (hm.trans (by norm_num)))
  · exact density_nonzero S h.ne' i

/-- Choose all coordinate densities at a fixed time for the summed estimate. -/
theorem exists_marginal_densities (hm : S.m < 1/2) {s : ℝ} (hs : 0 ≤ s) :
    ∃ f : Fin N → ℝ → ℝ, (∀ i, IntegrableOn (f i) I) ∧
      (∀ i, ∀ᵐ t ∂ν, f i (-t) = f i t) ∧ (∀ i, ∀ᵐ t ∂ν, 0 ≤ f i t) ∧
      ∀ i (g : ℝ → ℝ), ContinuousOn g I →
        S.tilted s (fun x => g (x i)) = mean (fun t => f i t * g t) := by
  choose f hf he hp hpair using exists_marginal_density S hm hs
  exact ⟨f, hf, he, hp, hpair⟩

end CubeSections.MarginalDensity

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeSections.Geometry
public import CubeSections.InverseWeight
public import CubeSections.LinearIdentity
public import CubeSections.Weighted

@[expose] public section

noncomputable section

namespace CubeSections.ReferenceField

open Matrix MeasureTheory Weighted
open scoped Matrix ContDiff

variable {N k : ℕ} {A : Matrix (Fin k) (Fin N) ℝ} {x : Fin N → ℝ}

/-- The test in §5 giving the reference energy identity, before applying B. -/
def test (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) : Fin N → ℝ :=
  (weights x * rho A) * proj (weights x) (normal A (weights x)) (rho A * x)

theorem smooth_test (x : Fin N → ℝ) (hu : IsUnit (Tangent.U A (Tangent.weight x))) :
    ContDiffAt ℝ ∞ (test A) x := by
  have hw : ContDiffAt ℝ ∞ (weights (ι := Fin N)) x := Tangent.smooth_weight x
  have hr : ContDiffAt ℝ ∞ (fun _ : Fin N → ℝ => rho A) x := contDiffAt_const
  have hv : ContDiffAt ℝ ∞ (fun y => weights y * (rho A * y)) x :=
    hw.mul (hr.mul contDiffAt_id)
  exact (hw.mul hr).mul (Tangent.smooth_mulVec (Tangent.smooth_P hu) hv)

theorem axis_eq (x : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    axis x i t = Tangent.coordLine x i t := by
  funext j
  by_cases h : i = j
  · subst j
    simp [axis, Tangent.coordLine]
  · simp [axis, Tangent.coordLine, h, Ne.symm h]

/-- Differentiate the actual inverse inside the reference test. -/
theorem deriv_test (hu : IsUnit (Tangent.U A (Tangent.weight x))) (i j : Fin N) :
    HasDerivAt (fun t => test A (Tangent.coordLine x i t) j)
      (dReference (weights x) x (rho A) (proj (weights x) (normal A (weights x)) (rho A * x))
        (normal A (weights x)) i j) 0 := by
  let C := fun t => normal A (weights (axis x i t))
  have hc (a : Fin N) :
      HasDerivAt (fun t => C t j a) (2 * x i * C 0 j i * C 0 i a) 0 := by
    simp only [C, axis_eq, Tangent.coordLine_zero]
    exact Tangent.hasDerivAt_P_entry hu i j a
  have hd := reference_axis_deriv x (rho A) i j C hc
  simp only [C, axis_eq, Tangent.coordLine_zero] at hd
  exact hd

theorem first_eq (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :
    Cutoff.first A x = (normal A (weights x)).diag * x :=
  diagonal_action _ _

/-- The ambient divergence on the kernel is the expression used by
`Weighted.smallmixed_of_divergence`. -/
theorem div_test (hu : IsUnit (Tangent.U A (Tangent.weight x))) (hk : A *ᵥ x = 0) :
    Tangent.coordDiv (Tangent.field A (test A)) x =
      referenceDiv (weights x) x (rho A) (normal A (weights x)) := by
  let dv := Matrix.of (dReference (weights x) x (rho A)
    (proj (weights x) (normal A (weights x)) (rho A * x)) (normal A (weights x)))
  rw [Tangent.coordDiv_field (v := test A) (dv := dv) hu (deriv_test hu),
    Tangent.fieldDiv_eq hk, dotProduct_mulVec, ← mulVec_transpose, LinearIdentity.B_symm,
    Tangent.L, diagonal_action]
  rfl

/-- A pointwise bound for the cutoff correction with no inverse powers of w. -/
theorem cross_le {m : ℝ} (hm : 0 ≤ m) (hrm : ∀ i, rho A i ≤ m)
    (hu : IsUnit (U A (weights x))) (hx : ∀ i, |x i| < 1) :
    |Cutoff.cross A (test A) x| ≤ m * (Tangent.Mstar A (Tangent.weight x) + delta (rho A)) := by
  have hw : ∀ i, 0 ≤ weights x i := Tangent.weight_nonneg (Cutoff.cube_sq hx)
  have hw1 : ∀ i, weights x i ≤ 1 := Tangent.weight_le_one x
  have hx1 := fun i => (hx i).le
  let P := normal A (weights x)
  let y := proj (weights x) P (rho A * x)
  have he : sqW (weights x) y ≤ delta (rho A) :=
    reference_energy_le (normal_symm _ _) (normal_proj hu) hw hw1 hx1 _
  rw [Cutoff.cross, first_eq]
  refine (reference_cutoff (normal_symm _ _) (normal_proj hu) hm hw hw1 hx1
    (rho_nonneg A) hrm P.diag y).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hm
  change _ ≤ sqW (weights x) P.diag + delta (rho A)
  nlinarith only [Real.sq_sqrt (sqW_nonneg hw P.diag), Real.sq_sqrt (sqW_nonneg hw y),
    sq_nonneg (Real.sqrt (sqW (weights x) P.diag) - Real.sqrt (sqW (weights x) y)),
    sqW_nonneg hw P.diag, sqW_nonneg hw y, he]

theorem abs_referenceDiv_le {m : ℝ} (hm : 0 ≤ m) (hrm : ∀ i, rho A i ≤ m)
    (hu : IsUnit (U A (weights x))) (hx : ∀ i, |x i| < 1) :
    |referenceDiv (weights x) x (rho A) (normal A (weights x))| ≤
      5 * m * (Tangent.Mstar A (Tangent.weight x) + delta (rho A)) + 4 * delta (rho A) := by
  have hw : ∀ i, 0 ≤ weights x i := Tangent.weight_nonneg (Cutoff.cube_sq hx)
  have hw1 : ∀ i, weights x i ≤ 1 := Tangent.weight_le_one x
  have hx1 := fun i => (hx i).le
  have hs := normal_symm A (weights x)
  have hp := normal_proj hu
  rw [referenceDiv_eq hs hp hw]
  refine (abs_sub _ _).trans (add_le_add
    (referenceRhs_majorant hs hp hm hw hw1 hx1 (rho_nonneg A) hrm) ?_)
  have he : 0 ≤ energy (weights x) (normal A (weights x)) (rho A * x) := sqW_nonneg hw _
  rw [abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) he)]
  exact mul_le_mul_of_nonneg_left (reference_energy_le hs hp hw hw1 hx1 _) (by norm_num)

variable (S : Section N k)

theorem measurable_weights : Measurable (fun z => weights (S.X z)) :=
  (continuous_iff_continuousAt.mpr
    (fun x => (Tangent.smooth_weight x).continuousAt)).measurable.comp S.measurable_X

theorem ae_unit : ∀ᵐ z ∂S.law, IsUnit (U S.A (weights (S.X z))) :=
  LinearIdentity.ae_unit S

theorem ae_nonneg : ∀ᵐ z ∂S.law, ∀ i, 0 ≤ weights (S.X z) i :=
  S.ae_open.mono fun _ hx => Tangent.weight_nonneg (Cutoff.cube_sq hx)

theorem ae_le_one : ∀ᵐ z ∂S.law, ∀ i, weights (S.X z) i ≤ 1 :=
  Filter.Eventually.of_forall fun _ => Tangent.weight_le_one _

theorem ae_abs_le_one : ∀ᵐ z ∂S.law, ∀ i, |S.X z i| ≤ 1 :=
  S.ae_open.mono fun _ hx i => (hx i).le

theorem div_test_ae :
    (fun z => Tangent.coordDiv (Tangent.field S.A (test S.A)) (S.X z)) =ᵐ[S.law]
      (fun z => referenceDiv (weights (S.X z)) (S.X z) (rho S.A)
        (normal S.A (weights (S.X z)))) :=
  (LinearIdentity.ae_unit S).mono fun z hu => div_test hu (S.X_ker z)

theorem integrable_referenceDiv (hm : S.m < 1/2) :
    Integrable (fun z => referenceDiv (weights (S.X z)) (S.X z) (rho S.A)
      (normal S.A (weights (S.X z)))) S.law := by
  have hb := (((S.M_integrable hm).add (integrable_const S.δ)).const_mul (5 * S.m)).add
    (integrable_const (4 * S.δ))
  have hw := measurable_weights S
  refine hb.mono' (referenceDiv_measurable (C := fun z => normal S.A (weights (S.X z)))
    hw S.measurable_X (normal_entry_measurable S.A hw) _).aestronglyMeasurable ?_
  filter_upwards [S.ae_open, ae_unit S] with z hx hu
  rw [Real.norm_eq_abs]
  exact abs_referenceDiv_le S.m_pos.le S.ρ_le_m hu hx

theorem integrable_cross (hm : S.m < 1/2) :
    Integrable (fun z => Cutoff.cross S.A (test S.A) (S.X z)) S.law := by
  refine Cutoff.integrable_cross_of_bound S.rows S.measurable_X S.ae_open smooth_test
    (((S.M_integrable hm).add (integrable_const S.δ)).const_mul S.m) ?_
  filter_upwards [S.ae_open, ae_unit S] with z hx hu
  exact cross_le S.m_pos.le S.ρ_le_m hu hx

/-- The zero-flux theorem applies to B W L₀ y₀. Both uncut terms are integrable. -/
theorem integral_referenceDiv_zero (hm : S.m < 1/2) :
    (∫ z, referenceDiv (weights (S.X z)) (S.X z) (rho S.A)
      (normal S.A (weights (S.X z))) ∂S.law) = 0 := by
  rw [← integral_congr_ae (div_test_ae S)]
  exact Cutoff.integral_div_zero S.rows S.measurable_X S.ae_open smooth_test
    (S.flux_zero smooth_test) ((integrable_referenceDiv S hm).congr (div_test_ae S).symm)
    (integrable_cross S hm)

/-- The integrated identity for the fixed reference weights in §5. -/
theorem reference_identity (hm : S.m < 1/2) :
    4 * (∫ z, energy (weights (S.X z)) (normal S.A (weights (S.X z))) (rho S.A * S.X z)
      ∂S.law) =
    ∫ z, referenceRhs (weights (S.X z)) (S.X z) (rho S.A)
      (normal S.A (weights (S.X z))) ∂S.law :=
  Weighted.reference_identity (ae_unit S) (measurable_weights S) S.measurable_X
    (ae_nonneg S) (ae_le_one S) (ae_abs_le_one S) (integrable_referenceDiv S hm)
    (integral_referenceDiv_zero S hm)

theorem energy_eq_Y (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :
    energy (weights x) (normal A (weights x)) ((normal A (weights x)).diag * x) =
      ∑ i, Tangent.weight x i * (Cutoff.Y A x i)^2 := by
  simp only [Cutoff.Y, Tangent.W, diagonal_action, first_eq]
  rfl

/-- The weighted square appearing in (smallmixed) is integrable independently
of any convention for the integral of a nonintegrable function. -/
theorem integrable_Y_sq (hm : S.m < 1/2) :
    Integrable (fun z => ∑ i, Tangent.weight (S.X z) i * (Cutoff.Y S.A (S.X z) i)^2) S.law := by
  simp_rw [← energy_eq_Y]
  have hw := measurable_weights S
  have hmeas := normal_energy_measurable S.A 1 hw
    ((normal_diag_measurable S.A hw).mul S.measurable_X)
  simp only [one_mul] at hmeas
  refine (S.M_integrable hm).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_unit S, ae_nonneg S, ae_abs_le_one S] with z hu hwz hx
  have h : 0 ≤ energy (weights (S.X z)) (normal S.A (weights (S.X z)))
      ((normal S.A (weights (S.X z))).diag * S.X z) := sqW_nonneg hwz _
  rw [Real.norm_eq_abs, abs_of_nonneg h]
  exact (energy_le (normal_symm _ _) (normal_proj hu) hwz _).trans (sqW_product_le hwz hx _)

/-- The first inequality in (smallmixed) with a constant uniform up to m₀. -/
theorem discrepancy_le {m₀ : ℝ} (hm : S.m ≤ m₀) (hm₀ : m₀ < 1/2) :
    (∫ z, ∑ i, Tangent.weight (S.X z) i *
      (Tangent.l S.A (Tangent.weight (S.X z)) i - 3/2 * S.ρ i)^2 ∂S.law) ≤
      2 * (2 / (1 - Real.sqrt (2*m₀)) + 1/2)^2 * S.m * S.δ := by
  have ht := hm.trans_lt hm₀
  exact (S.discrepancy_le_mJ ht).trans ((mul_le_mul_of_nonneg_left
    (S.J_le_uniform hm hm₀ (LinearIdentity.sum_Dcoord_sq_le S ht)) S.m_pos.le).trans_eq (by ring))

/-- Constant in the second inequality in (smallmixed). -/
def energyConstant (m₀ : ℝ) : ℝ :=
  let a := 2 / (1 - Real.sqrt (2*m₀))
  2 * (2 * (a + 1/2)^2) + 45/8 * (a^2 + 1)

theorem energyConstant_pos (m₀ : ℝ) : 0 < energyConstant m₀ := by
  unfold energyConstant
  dsimp only
  positivity

/-- The second estimate in (smallmixed) for the actual section law. -/
theorem smallmixed {m₀ : ℝ} (hm : S.m ≤ m₀) (hm₀ : m₀ < 1/2) :
    (∫ z, ∑ i, Tangent.weight (S.X z) i * (Cutoff.Y S.A (S.X z) i)^2 ∂S.law) ≤
      energyConstant m₀ * S.m * S.δ := by
  have ht := hm.trans_lt hm₀
  have hQ := LinearIdentity.sum_Dcoord_sq_le S ht
  simp_rw [← energy_eq_Y]
  exact Weighted.smallmixed_of_divergence (M := (2 / (1 - Real.sqrt (2*m₀)))^2)
    (J := 2 * (2 / (1 - Real.sqrt (2*m₀)) + 1/2)^2)
    (ae_unit S) (measurable_weights S) S.measurable_X S.m_pos.le S.ρ_le_m
    (ae_nonneg S) (ae_le_one S) (ae_abs_le_one S)
    (S.M_integrable ht) (S.M_le_uniform hm hm₀ hQ)
    (S.J_integrable ht) (S.J_le_uniform hm hm₀ hQ)
    (integral_referenceDiv_zero S ht)

/-- The intermediate estimate for the fixed diagonal L₀. -/
theorem reference_energy_bound {m₀ : ℝ} (hm : S.m ≤ m₀) (hm₀ : m₀ < 1/2) :
    (∫ z, energy (weights (S.X z)) (normal S.A (weights (S.X z))) (rho S.A * S.X z)
      ∂S.law) ≤ 5/4 * ((2 / (1 - Real.sqrt (2*m₀)))^2 + 1) * S.m * S.δ := by
  have ht := hm.trans_lt hm₀
  exact Weighted.reference_energy_integral
    (B := fun z => normal S.A (weights (S.X z))) (W := fun z => weights (S.X z))
    (X := S.X) (M := (2 / (1 - Real.sqrt (2*m₀)))^2)
    (Filter.Eventually.of_forall fun z => normal_symm S.A (weights (S.X z)))
    ((ae_unit S).mono fun _ hu => normal_proj hu)
    S.m_pos.le (rho_nonneg S.A) S.ρ_le_m (ae_nonneg S) (ae_le_one S) (ae_abs_le_one S)
    (S.M_integrable ht) (S.M_le_uniform hm hm₀ (LinearIdentity.sum_Dcoord_sq_le S ht))
    (reference_identity S ht)

/-- Identification with the square of the Euclidean length of S L x. -/
theorem Y_sq_eq_SLx (hu : IsUnit (U A (weights x))) (hw : ∀ i, 0 ≤ weights x i) :
    (∑ i, Tangent.weight x i * (Cutoff.Y A x i)^2) =
      ∑ a, (Tangent.S A (Tangent.weight x) *ᵥ Cutoff.first A x) a ^ 2 := by
  rw [← energy_eq_Y, first_eq]
  exact energy_gram (normal_symm _ _) (normal_proj hu) (Tangent.S_gram A hw) _

/-- The paper's form of the second inequality in (smallmixed). -/
theorem smallmixed_SLx {m₀ : ℝ} (hm : S.m ≤ m₀) (hm₀ : m₀ < 1/2) :
    (∫ z, ∑ a, (Tangent.S S.A (Tangent.weight (S.X z)) *ᵥ Cutoff.first S.A (S.X z)) a ^ 2
      ∂S.law) ≤ energyConstant m₀ * S.m * S.δ := by
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (smallmixed S hm hm₀)
  filter_upwards [ae_unit S, ae_nonneg S] with z hu hw
  exact (Y_sq_eq_SLx hu hw).symm

end CubeSections.ReferenceField

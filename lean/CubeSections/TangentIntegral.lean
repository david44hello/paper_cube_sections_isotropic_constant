-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Law
public import CubeSections.Divergence
public import CubeSections.Cutoff
@[expose] public section
noncomputable section
namespace CubeSections.Section
open Matrix MeasureTheory Tangent Cutoff Filter
open scoped Matrix ContDiff
variable {N k : ℕ} (S : Section N k)

theorem ae_ker : ∀ᵐ z ∂S.law, S.A *ᵥ S.X z = 0 :=
  Eventually.of_forall S.X_ker

theorem integral_cutField {v : (Fin N → ℝ) → Fin N → ℝ}
    (hv : ∀ x, IsUnit (U S.A (Tangent.weight x)) → ContDiffAt ℝ ∞ v x)
    {φ : ℝ → ℝ} {b : ℝ} (hc : ContDiff ℝ ∞ φ) (hφ : ∀ t ≤ b, φ t = 0) :
    (∫ z, coordDiv (cutField S.A φ v) (S.X z) ∂S.law) = 0 := by
  let F := fun x => S.Qᵀ *ᵥ cutField S.A φ v (S.Q *ᵥ x)
  have hF : ContDiff ℝ ∞ F :=
    (S.Qᵀ.mulVecLin.toContinuousLinearMap.contDiff).comp
      ((smooth_cutField S.A hc hφ hv).comp S.Q.mulVecLin.toContinuousLinearMap.contDiff)
  have hd := Divergence.integral_coordDiv_zero S.Q_orth hF
    (fun x i hi => cutField_normal_flux S.Q_projection φ v hi)
  have he (z : E (N-k)) : coordDiv (cutField S.A φ v) (S.X z) = coordDiv F z.ofLp := by
    rw [← S.Q_apply]
    exact (coordDiv_section_cutField S.Q_projection _ hc hφ hv).symm
  simp_rw [he]
  rw [S.law_eq_region (coordDiv F), region, hd, zero_div]

theorem flux_zero {v : (Fin N → ℝ) → Fin N → ℝ}
    (hv : ∀ x, IsUnit (U S.A (Tangent.weight x)) → ContDiffAt ℝ ∞ v x) :
    FluxZero S.law S.X S.A v :=
  fun j => S.integral_cutField hv (smooth_χ j) (χ_zero j)

theorem flux_first : FluxZero S.law S.X S.A (first S.A) :=
  S.flux_zero smooth_first

theorem flux_third : FluxZero S.law S.X S.A (third S.A) :=
  S.flux_zero smooth_third

theorem flux_id : FluxZero S.law S.X S.A id := S.flux_zero (fun _ _ => contDiffAt_id)

def M := ∫ z, Mstar S.A (Tangent.weight (S.X z)) ∂S.law
def invTrace := ∫ z, (T S.A (Tangent.weight (S.X z))).trace ∂S.law
def mixed := ∫ z, mixedS S.A (S.X z) ∂S.law
def diagTerm := ∫ z, diagSum S.A 3 (S.X z) ∂S.law

theorem trace_integrable (hm : S.m < 1/2) :
    Integrable (fun z => (T S.A (Tangent.weight (S.X z))).trace) S.law :=
  integrable_trace S.rows S.ρ_le_m hm S.measurable_X S.ae_open S.ae_ker S.flux_first

theorem M_integrable (hm : S.m < 1/2) :
    Integrable (fun z => Mstar S.A (Tangent.weight (S.X z))) S.law :=
  integrable_Mstar_of_trace S.rows S.ρ_le_m S.measurable_X S.ae_open (S.trace_integrable hm)

theorem M_le_trace (hm : S.m < 1/2) : S.M ≤ S.m * S.invTrace :=
  integral_Mstar_le S.rows S.ρ_le_m S.measurable_X S.ae_open (S.trace_integrable hm)

/-- The inverse trace estimate of Proposition 3.1. -/
theorem inverse_trace (hm : S.m < 1/2) :
    S.invTrace ≤ 3/2*k + 2*S.M ∧ 3/2*k + 2*S.M ≤ 3/2*k/(1-2*S.m) :=
  ⟨Cutoff.inverse S.rows S.ρ_le_m hm S.measurable_X S.ae_open S.ae_ker S.flux_first,
   Cutoff.inverse_upper S.rows S.ρ_le_m hm S.measurable_X S.ae_open S.ae_ker S.flux_first⟩

/-- The mixed term enters the inertia identity with a plus sign. -/
theorem inertia_identity (hm : S.m < 1/2) : S.D = S.diagTerm + 2*S.mixed := by
  rw [S.D_identity]
  exact inertia_main S.rows S.ρ_le_m hm S.measurable_X S.ae_open S.ae_ker S.flux_first S.flux_id

theorem diagonal_bound (hm : S.m < 1/2) : |S.diagTerm - 2/5*k| ≤ 9/10*S.M :=
  inertia_error S.rows S.ρ_le_m hm S.measurable_X S.ae_open S.ae_ker S.flux_first S.flux_third

theorem inertia_bound (hm : S.m < 1/2) : |S.D - 2*S.mixed - 0.4*k| ≤ 0.9*S.M := by
  rw [S.inertia_identity hm, add_sub_cancel_right]
  norm_num
  have h := S.diagonal_bound hm
  norm_num at h
  exact h

end CubeSections.Section

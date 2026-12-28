-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Replacement
public import CubeSections.AppliedCubic
public import CubeSections.FrozenCubic
public import CubeSections.Deductions
@[expose] public section
noncomputable section
namespace CubeSections
open MeasureTheory Set Matrix Real
open scoped ContDiff

namespace Replacement
open AppliedCubic FieldDiv

def frozenBound (m₀ : ℝ) := FrozenCubic.frozenConstant (Mbound m₀)
def oddBound (m₀ : ℝ) := cubicConstant m₀ (rConstant m₀) (rConstant m₀) (frozenBound m₀)
def evenBound (m₀ : ℝ) := cubicConstant m₀ (rConstant m₀) (lambdaConstant m₀) (frozenBound m₀)
def diagBound (m₀ : ℝ) := correctionConstant m₀ (rConstant m₀) (lambdaConstant m₀)

lemma abs_mean_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) :
    |∫ z, f z ∂μ| ≤ ∫ z, |f z| ∂μ := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) f

/-- Odd-field estimate with one constant valid throughout the indicated range. -/
theorem odd_estimate {m₀ : ℝ} (h₀ : m₀ < 1/2) :
    Primitives.OddEstimate m₀ (oddConstant m₀ (oddBound m₀)) := by
  apply odd_of_cubic h₀
  intro N k S hm g hg ho hd
  refine (abs_mean_le S.law _).trans (oddCubic_of_bounds S hm h₀ hg hd
    (r_bound S hm h₀) ?_)
  exact FrozenCubic.integral_abs_cubic_Rstar S
    (show 0 ≤ Mbound m₀ from sq_nonneg _)
    (fun _ hF => Polycoordinate.polycoordinate_smooth S hm h₀ hF) hg ho hd

/-- The mean-zero version of the even-field estimate. -/
theorem even_estimate {m₀ : ℝ} (h₀ : m₀ < 1/2) :
    Primitives.EvenEstimate m₀ (evenConstant m₀ (evenBound m₀) (diagBound m₀)) := by
  apply even_of_cubic h₀
  intro N k S hm g hg he hd hmean
  have hr := r_bound S hm h₀
  have hl := lambda_bound S hm h₀ hg hd hmean
  constructor
  · refine (abs_mean_le S.law _).trans (evenCubic_of_bounds S hm h₀ hg hd hr hl ?_)
    exact FrozenCubic.integral_abs_cubic_Λstar_transpose S
      (show 0 ≤ Mbound m₀ from sq_nonneg _)
      (fun _ hF => Polycoordinate.polycoordinate_smooth S hm h₀ hF) hg he hd
  · exact diagCorrection_of_bounds S hm h₀ hg hd hr hl

end Replacement

open Replacement

/-- Theorem 1.7. The constant is uniform in both dimensions, the section,
the family of tests and all nonnegative smoothing times. -/
theorem marginal {m₀ : ℝ} (_h : 0 < m₀) (h₀ : m₀ < 1/2) : Marginal m₀ :=
  marginal_of_tests (abs_nonneg _) (abs_nonneg _) (odd_estimate h₀) (even_estimate h₀)

/-- Theorem 1.2. The intrinsic volume expansion follows from the marginal estimate. -/
theorem volume_expansion {m₀ : ℝ} (h : 0 < m₀) (h₀ : m₀ < 1/2) : Volume m₀ :=
  volume_of_marginal h₀ (marginal h h₀)

/-- Theorem 1.3. The first two coefficients of the inertia deficit are 2/5 and 18/175. -/
theorem inertia_expansion {m₀ : ℝ} (_h : 0 < m₀) (h₀ : m₀ < 1/2) : InertiaExpansion m₀ :=
  Primitives.inertia_of_tests h₀ (abs_nonneg _) (abs_nonneg _) (odd_estimate h₀) (even_estimate h₀)

end CubeSections

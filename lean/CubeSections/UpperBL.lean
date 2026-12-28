-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
public import CubeSections.SecondBL
public import CubeSections.SincIntegral

/-! Geometric Brascamp–Lieb for the absolute Fourier product in §2. -/

@[expose] public section
noncomputable section
namespace CubeSections.UpperBL

open Real MeasureTheory
open scoped RealInnerProductSpace

variable {N k : ℕ} (S : Section N k)

/-- The one-dimensional test for the unit direction of a column. -/
def test (ρ t : ℝ) : ℝ := |sinc (√ρ * t)| ^ (1 / ρ)

theorem test_nonneg (ρ t : ℝ) : 0 ≤ test ρ t :=
  Real.rpow_nonneg (abs_nonneg _) _

theorem test_measurable (ρ : ℝ) : Measurable (test ρ) :=
  (continuous_sinc.abs.measurable.comp (measurable_const.mul measurable_id)).pow_const _

/-- The outer weight cancels the reciprocal power. A zero column gives sinc 0 = 1. -/
theorem test_direction (i : Fin N) (y : E k) :
    (test (S.ρ i) ⟪SecondBL.direction S i, y⟫) ^ S.ρ i =
      |sinc ⟪SecondBL.col S i, y⟫| := by
  rcases (S.ρ_nonneg i).eq_or_lt with hi | hi
  · simp [hi.symm, SecondBL.col_zero S hi.symm]
  rw [test, SecondBL.direction, real_inner_smul_left,
    mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hi).ne',
    ← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ _ hi.ne', Real.rpow_one]

/-- Distribute the k-dimensional normalization using the trace identity,
then change scale on each copy of the real line. -/
theorem normalized_prod_eq :
    (√(6 * π))⁻¹ ^ k * (∏ i, (∫ t, test (S.ρ i) t) ^ S.ρ i) =
      ∏ i, ((√(6 * π * S.ρ i))⁻¹ * (∫ t : ℝ, |sinc t| ^ (1 / S.ρ i))) ^ S.ρ i := by
  rw [← Real.rpow_natCast, ← S.sum_ρ, Real.rpow_sum_of_pos (by positivity),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.mul_rpow (by positivity) (integral_nonneg (test_nonneg _))]
  unfold test
  rw [SincIntegral.scaled_sinc_integral_eq]

/- As in SecondBL.geometricBL_nonneg, use only positive weights in the
published inequality. This avoids requiring an integrable test at ρ = 0. -/
private abbrev Active := Fin (Fintype.card {i // 0 < S.ρ i})

private def index (j : Active S) : Fin N :=
  ((Fintype.equivFin {i // 0 < S.ρ i}).symm j).val

private theorem index_injective : Function.Injective (index S) :=
  Subtype.val_injective.comp (Fintype.equivFin {i // 0 < S.ρ i}).symm.injective

private theorem active_pos (j : Active S) : 0 < S.ρ (index S j) :=
  ((Fintype.equivFin {i // 0 < S.ρ i}).symm j).property

private theorem inactive_zero (i : Fin N) (hi : i ∉ Set.range (index S)) : S.ρ i = 0 := by
  symm
  apply (S.ρ_nonneg i).eq_or_lt.resolve_right
  intro h
  exact hi ⟨Fintype.equivFin {i // 0 < S.ρ i} ⟨i, h⟩, by simp [index]⟩

private theorem active_resolution (y : E k) :
    ∑ j, (S.ρ (index S j) * ⟪SecondBL.direction S (index S j), y⟫) •
      SecondBL.direction S (index S j) = y := by
  refine Eq.trans (Fintype.sum_of_injective (index S) (index_injective S) _
    (fun i => (S.ρ i * ⟪SecondBL.direction S i, y⟫) • SecondBL.direction S i)
    ?_ (fun _ => rfl)) (SecondBL.resolution S y)
  intro i hi
  simp [inactive_zero S i hi]

private theorem active_prod (g : Fin N → ℝ) :
    (∏ j, g (index S j) ^ S.ρ (index S j)) = ∏ i, g i ^ S.ρ i := by
  refine Fintype.prod_of_injective (index S) (index_injective S) _ _ ?_ (fun _ => rfl)
  intro i hi
  simp [inactive_zero S i hi]

private theorem active_sinc_prod (y : E k) :
    (∏ j, (test (S.ρ (index S j)) ⟪SecondBL.direction S (index S j), y⟫) ^
      S.ρ (index S j)) = ∏ i, |sinc ⟪SecondBL.col S i, y⟫| := by
  rw [active_prod S (fun i => test (S.ρ i) ⟪SecondBL.direction S i, y⟫)]
  exact Finset.prod_congr rfl fun i _ => test_direction S i y

private theorem active_integrable (hm : S.m ≤ 0.02) (j : Active S) :
    Integrable (test (S.ρ (index S j))) :=
  SincIntegral.integrable_scaled_sinc (active_pos S j) ((S.ρ_le_m _).trans hm)

variable (hBL : Published.GeometricBL) (hm : S.m ≤ 0.02)

include hBL hm

/-- Absolute integrability of the Fourier product in angular frequency. -/
theorem integrable_abs_sinc_prod :
    Integrable (fun y : E k => ∏ i, |sinc ⟪SecondBL.col S i, y⟫|) := by
  have h := (hBL (fun j => SecondBL.direction S (index S j)) (fun j => S.ρ (index S j))
    (fun j => SecondBL.norm_direction S _ (active_pos S j)) (active_pos S)
    (active_resolution S) (fun j => test (S.ρ (index S j)))
    (fun _ => test_nonneg _) (fun _ => test_measurable _) (active_integrable S hm)).1
  simp_rw [active_sinc_prod S] at h
  exact h

/-- Integrability of the signed product for Fourier inversion. -/
theorem integrable_sinc_prod :
    Integrable (fun y : E k => ∏ i, sinc ⟪SecondBL.col S i, y⟫) := by
  apply (integrable_norm_iff (Continuous.aestronglyMeasurable (by fun_prop))).mp
  simpa only [Real.norm_eq_abs, Finset.abs_prod] using integrable_abs_sinc_prod S hBL hm

/-- The geometric BL estimate before bounding the individual scalar integrals. -/
theorem integral_abs_sinc_prod_le_prod :
    (√(6 * π))⁻¹ ^ k * (∫ y : E k, ∏ i, |sinc ⟪SecondBL.col S i, y⟫|) ≤
      ∏ i, ((√(6 * π * S.ρ i))⁻¹ * (∫ t : ℝ, |sinc t| ^ (1 / S.ρ i))) ^ S.ρ i := by
  have h := (hBL (fun j => SecondBL.direction S (index S j)) (fun j => S.ρ (index S j))
    (fun j => SecondBL.norm_direction S _ (active_pos S j)) (active_pos S)
    (active_resolution S) (fun j => test (S.ρ (index S j)))
    (fun _ => test_nonneg _) (fun _ => test_measurable _) (active_integrable S hm)).2
  simp_rw [active_sinc_prod S, active_prod S (fun i => ∫ t, test (S.ρ i) t)] at h
  rw [← normalized_prod_eq S]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Upper bound in §2 with the explicit cubic remainder. -/
theorem integral_abs_sinc_prod_le_exp :
    (√(6 * π))⁻¹ ^ k * (∫ y : E k, ∏ i, |sinc ⟪SecondBL.col S i, y⟫|) ≤
      exp (-0.15 * S.δ + 0.132 * ∑ i, S.ρ i ^ 3) :=
  (integral_abs_sinc_prod_le_prod S hBL hm).trans (SincIntegral.sinc_product_le_exp S hm)

end CubeSections.UpperBL

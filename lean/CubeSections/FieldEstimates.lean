-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.TestBounds
public import CubeSections.MarginalZero
@[expose] public section
noncomputable section
namespace CubeSections.FieldDiv
open MeasureTheory Set Real
open scoped ContDiff
variable {N k : ℕ} (S : Section N k) {m₀ : ℝ} {g : Tests N}

theorem integral_lambda_interval (hm : S.m < 1/2)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) Primitives.I) :
    (∫ z, lambdaBlock S.A g (S.X z) ∂S.law) =
      (∫ z, evenTest S.A g 0 (S.X z) ∂S.law) +
      2 * (∫ z, lambdaY S.A g (S.X z) ∂S.law) +
      ∫ z, diagCorrection S.A g 0 (S.X z) ∂S.law := by
  choose q hq he hd using fun i => extend_interval ((hg i).of_le (by simp))
  rw [← integral_congr_test S he (lambdaBlock S.A)
    (fun x hv _ => by simp only [lambdaBlock, hv]),
    ← integral_congr_test S he (fun p => evenTest S.A p 0)
      (fun x hv _ => by
        simp only [evenTest, evenScalar]
        exact Finset.sum_congr rfl fun i _ => by rw [show q i (x i) = g i (x i) from congrFun hv i]),
    ← integral_congr_test S he (lambdaY S.A) (fun x hv _ => by simp only [lambdaY, hv]),
    ← integral_congr_test S he (fun p => diagCorrection S.A p 0)
      (fun x hv _ => by simp only [diagCorrection, hv])]
  exact integral_lambdaBlock S (S.trace_integrable hm) (fun i => (hq i).continuous) 0

def oddConstant (m₀ C : ℝ) := |3*replacementConstant m₀ + 2*crossBound m₀ + 2*C|
def evenConstant (m₀ C D : ℝ) := |5*crossBound m₀ + 2*ReferenceField.energyConstant m₀ +
    2*replacementConstant m₀ + D + 2*C|

theorem odd_of_cubic {C : ℝ} (h₀ : m₀ < 1/2)
    (hc : ∀ {N k : ℕ} (S : Section N k), S.m ≤ m₀ → ∀ g : Tests N,
      (∀ i, ContDiffOn ℝ ∞ (g i) Primitives.I) →
      (∀ i t, t ∈ Primitives.I → g i (-t) = -g i t) →
      (∀ i t, t ∈ Primitives.I → |Primitives.fieldDeriv (g i) t| ≤ 1) →
      |∫ z, oddCubic S.A g (S.X z) ∂S.law| ≤ C * S.scale) :
    Primitives.OddEstimate m₀ (oddConstant m₀ C) := by
  intro N k S hm g hg he hd
  choose q hq heq _ using fun i => extend_interval ((hg i).of_le (by simp))
  rw [primitives_odd S (S.trace_integrable (hm.trans_lt h₀)) hq heq]
  have ht := abs_le.mp (odd_test_bound S hm h₀ hg hd)
  have hx := abs_le.mp (oddCross_bound S hm h₀ hg hd)
  have hr := abs_le.mp (hc S hm g hg he hd)
  have hs : 0 ≤ S.scale := mul_nonneg (sqrt_nonneg _) S.δ_pos.le
  unfold oddConstant
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_abs_self _) hs)
  exact abs_le.mpr ⟨by linarith [ht.1, hx.1, hr.1], by linarith [ht.2, hx.2, hr.2]⟩

theorem even_of_cubic {C D : ℝ} (h₀ : m₀ < 1/2)
    (hc : ∀ {N k : ℕ} (S : Section N k), S.m ≤ m₀ → ∀ g : Tests N,
      (∀ i, ContDiffOn ℝ ∞ (g i) Primitives.I) →
      (∀ i t, t ∈ Primitives.I → g i (-t) = g i t) →
      (∀ i t, t ∈ Primitives.I → |Primitives.fieldDeriv (g i) t| ≤ 1) →
      (∀ i, Primitives.avg (fun t => Primitives.w t * g i t) = 0) →
      |∫ z, evenCubic S.A g (S.X z) ∂S.law| ≤ C * S.scale ∧
      |∫ z, diagCorrection S.A g 0 (S.X z) ∂S.law| ≤ D * S.scale) :
    Primitives.EvenEstimate m₀ (evenConstant m₀ C D) := by
  intro N k S hm g hg he hd hmu
  choose q hq heq _ using fun i => extend_interval ((hg i).of_le (by simp))
  have hp := hm.trans_lt h₀
  rw [primitives_even S (S.trace_integrable hp) hq heq, integral_lambda_interval S hp hg]
  have ht := abs_le.mp (even_test_bound S hm h₀ hg hd)
  rw [evenLeading_zero] at ht
  have hx := abs_le.mp (evenCross_bound S hm h₀ hd)
  have hv := abs_le.mp (evenSquare_bound S hm h₀ hg hd)
  have hy := abs_le.mp (lambdaY_bound S hm h₀ hg hd)
  obtain ⟨h₁,h₂⟩ := hc S hm g hg he hd hmu
  have hr := abs_le.mp h₁
  have hδ := abs_le.mp h₂
  have hs : 0 ≤ S.scale := mul_nonneg (sqrt_nonneg _) S.δ_pos.le
  unfold evenConstant
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_abs_self _) hs)
  apply abs_le.mpr
  constructor <;> linarith only [ht.1,ht.2,hx.1,hx.2,hv.1,hv.2,hy.1,hy.2,hr.1,hr.2,hδ.1,hδ.2]

end CubeSections.FieldDiv

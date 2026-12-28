-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Inertia
public import CubeSections.MarginalZero
@[expose] public section
noncomputable section
open MeasureTheory Real Set Matrix
open scoped ContDiff
namespace CubeSections
namespace Primitives

/-- Center the even polynomial so the same mean-zero estimate also serves
for the quartic marginal theorem. -/
def centeredTest (t : ℝ) := (w t - 4/5)/4

lemma centered_deriv {t : ℝ} (ht : t ∈ I) :
    fieldDeriv centeredTest t = -t*w t + 2/5*t := by
  have hd : HasDerivAt (fun s => w s * centeredTest s) (-t*w t + 2/5*t) t := by
    convert (hasDerivAt_w t).mul (((hasDerivAt_w t).sub_const (4/5)).div_const 4) using 1
    · rfl
    ring
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) t ht)

lemma centered_bound {t : ℝ} (ht : t ∈ I) : |fieldDeriv centeredTest t| ≤ 1 := by
  rw [centered_deriv ht, show -t*w t + 2/5*t = t*(2/5-w t) by ring, abs_mul]
  have ht' : |t| ≤ 1 := abs_le.mpr ht
  refine (mul_le_of_le_one_left (abs_nonneg _) ht').trans (abs_le.mpr ?_)
  have h₁ : 0 ≤ w t := Inertia.w_nonneg ht'
  have h₂ : w t ≤ 1 := Inertia.w_le_one t
  constructor <;> linarith

lemma centered_mean : avg (fun t => w t * centeredTest t) = 0 := by
  have he : (fun t => w t * centeredTest t) =
      (fun t : ℝ => 1/20 + (-3/10)*t^2 + 1/4*t^4 + 0*t^6) := by
    funext t
    unfold w centeredTest
    unfold w
    ring
  rw [he]
  change Inertia.mean _ = _
  rw [Inertia.mean_poly]
  norm_num

lemma centered_quartic : avg (fun t => w t * centeredTest t * (3*w t - 2)) = 4/175 := by
  have he : (fun t => w t * centeredTest t * (3*w t - 2)) =
      (fun t => (1/4:ℝ)*(Inertia.w t * Inertia.evenTest t)) := by
    funext t
    unfold centeredTest Inertia.evenTest Inertia.v Inertia.w w
    ring
  rw [he, avg_const_mul]
  change 1/4 * Inertia.mean _ = _
  rw [Inertia.mean_evenTest]
  norm_num

lemma odd_deriv {t : ℝ} (ht : t ∈ I) : fieldDeriv Inertia.h t = Inertia.dh t :=
  (Inertia.wh_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) t ht)

variable {N k : ℕ} (S : Section N k)

lemma centered_pairing (x : E (N-k)) (hx : ∀ i, |S.X x i| < 1) :
    evenField S.A (fun _ => centeredTest) (S.frame x) = -Cutoff.mixedS S.A (S.X x) := by
  let y := Cutoff.Y S.A (S.X x)
  have hy : yField S.A (S.frame x) = y := by
    unfold yField y Cutoff.Y Cutoff.first Tangent.W Tangent.L
    congr 1
    funext i
    simp only [Matrix.mulVec_diagonal]
    rfl
  have hz : S.X x ⬝ᵥ y = 0 := by
    unfold y Cutoff.Y
    rw [dotProduct_mulVec, Tangent.xP_zero (S.X_ker x), zero_dotProduct]
  rw [evenField, hy, Cutoff.mixedS_eq _ hx]
  calc
    _ = -(∑ i, S.X x i * Tangent.weight (S.X x) i * y i) + 2/5*(S.X x ⬝ᵥ y) := by
      rw [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [centered_deriv (show S.frame x i ∈ I from abs_le.mp (hx i).le)]
      change y i * (-(S.X x i)*w (S.X x i) + 2/5*S.X x i) =
        -(S.X x i * w (S.X x i) * y i) + 2/5 * (S.X x i * y i)
      ring
    _ = _ := by rw [hz, mul_zero, add_zero]

lemma centered_main : evenMain S.A (fun _ => centeredTest) = 4/175 * S.δ := by
  simp only [evenMain, centered_quartic, ← Finset.sum_mul]
  rw [mul_comm]
  rfl

lemma odd_pairing (x : E (N-k)) (hx : ∀ i, |S.X x i| < 1) :
    oddField S.A (fun _ => Inertia.h) (S.frame x) = Cutoff.diagSum S.A 5 (S.X x) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [odd_deriv (show S.frame x i ∈ I from abs_le.mp (hx i).le)]
  change Tangent.l S.A (Tangent.weight (S.X x)) i * (w (S.X x i) * (1-5*S.X x i^2)) = _
  rw [← mul_assoc, mul_comm _ (w _)]
  rfl

lemma odd_inertia {m₀ Co : ℝ} (hm : S.m ≤ m₀) (ho : OddEstimate m₀ Co) :
    |S.diagTerm - 2/5*k| ≤ 3/5*Co*S.scale := by
  have he : expect S.frame (oddField S.A (fun _ => Inertia.h)) =
      (∫ x, Cutoff.diagSum S.A 5 (S.X x) ∂S.law) := by
    suffices h : (∫ x, oddField S.A (fun _ => Inertia.h) (S.frame x) ∂S.law) = _ by
      rw [S.law_integral] at h
      exact h
    exact integral_congr_ae (S.ae_open.mono fun x hx => odd_pairing S x hx)
  have hh := ho S hm (fun _ => Inertia.h)
    (fun _ => by unfold Inertia.h Inertia.w; fun_prop)
    (fun _ t _ => Inertia.h_odd t)
    (fun _ t ht => by rw [odd_deriv ht]; exact Inertia.abs_dh_le (abs_le.mpr ht))
  rw [he] at hh
  rw [Section.diagTerm, Cutoff.integral_diagSum_rescale S.rows S.measurable_X S.ae_open,
    abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3/5), mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

lemma even_inertia {m₀ Ce : ℝ} (hm : S.m ≤ m₀) (he : EvenEstimate m₀ Ce) :
    |S.mixed - 9/175*S.δ| ≤ Ce*S.scale := by
  have hv : expect S.frame (evenField S.A (fun _ => centeredTest)) = -S.mixed := by
    have h := integral_congr_ae (S.ae_open.mono fun x hx => centered_pairing S x hx)
    rw [S.law_integral, integral_neg] at h
    exact h
  have hh := he S hm (fun _ => centeredTest)
    (fun _ => by unfold centeredTest w; fun_prop)
    (fun _ t _ => by simp [centeredTest, w])
    (fun _ _ ht => centered_bound ht) (fun _ => centered_mean)
  rw [hv, centered_main] at hh
  rw [← abs_neg]
  convert hh using 2
  ring

theorem inertia_of_tests {m₀ Co Ce : ℝ} (h₀ : m₀ < 1/2) (hCo : 0 ≤ Co) (hCe : 0 ≤ Ce)
    (ho : OddEstimate m₀ Co) (he : EvenEstimate m₀ Ce) : InertiaExpansion m₀ := by
  refine ⟨3/5*Co+2*Ce, by positivity, ?_⟩
  intro N k S hm
  have hh := abs_le.mp (odd_inertia S hm ho)
  have hv := abs_le.mp (even_inertia S hm he)
  dsimp only
  rw [S.inertia_identity (hm.trans_lt h₀)]
  exact abs_le.mpr ⟨by linarith [hh.1,hv.1], by linarith [hh.2,hv.2]⟩

end Primitives
end CubeSections

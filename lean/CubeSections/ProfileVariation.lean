-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Deficit
@[expose] public section
noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace CubeSections

namespace Variation
def center (f : ℝ → ℝ) (x : ℝ) := (∫ u in (0:ℝ)..x, f u) - x * ∫ u in (0:ℝ)..1, f u

lemma center_bound {f : ℝ → ℝ} {K : ℝ} (hf : Continuous f)
    (hb : ∀ u ∈ Icc (0:ℝ) 1, |f u| ≤ K) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |center f t| ≤ 2*K*(t*(1-t^2)) := by
  have h₁ : |∫ u in (0:ℝ)..t, f u| ≤ K*t := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := 0) (b := t)
      (C := K) (by
        rw [uIoc_of_le ht.1]
        intro u hu
        rw [Real.norm_eq_abs]
        exact hb u ⟨hu.1.le, hu.2.trans ht.2⟩)
    simpa [Real.norm_eq_abs, abs_of_nonneg ht.1] using h
  have h₂ : |∫ u in t..1, f u| ≤ K*(1-t) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := t) (b := 1)
      (C := K) (by
        rw [uIoc_of_le ht.2]
        intro u hu
        rw [Real.norm_eq_abs]
        exact hb u ⟨ht.1.trans hu.1.le, hu.2⟩)
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h
  have he : center f t = (1-t)*(∫ u in (0:ℝ)..t, f u) - t*(∫ u in t..1, f u) := by
    rw [center, ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 t) (hf.intervalIntegrable t 1)]
    ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
  apply (add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left h₂ ht.1)).trans
  have hk := (abs_nonneg (f t)).trans (hb t ht)
  have htt : t^2 ≤ t := by nlinarith [ht.1,ht.2]
  linarith only [mul_le_mul_of_nonneg_left htt (mul_nonneg hk ht.1)]

lemma ibp {g F h : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hh : Continuous h)
    (hd : ∀ t, HasDerivAt F (h t) t) (hz : F 0 = 0) (ho : F 1 = 0) :
    (∫ t in (0:ℝ)..1, h t * g t) = ∫ t in (0:ℝ)..1, F t * (-deriv g t) := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) hc.continuousOn hg.continuous.continuousOn
    (fun t _ => hd t) (fun t _ => (hg.differentiable one_ne_zero t).hasDerivAt)
    (hh.intervalIntegrable _ _) ((hg.continuous_deriv le_rfl).intervalIntegrable _ _)
  simp only [ho, hz, zero_mul, sub_zero, zero_sub] at he
  simp only [mul_neg, intervalIntegral.integral_neg, he, neg_neg]

theorem variation {g f : ℝ → ℝ} {K : ℝ} (hf : Continuous f)
    (hb : ∀ u ∈ Icc (0:ℝ) 1, |f u| ≤ K) (hg : ContDiff ℝ 1 g)
    (hm : AntitoneOn g (Ici 0)) (hn : (∫ u in (0:ℝ)..1, g u) = 1) :
    |(∫ t in (0:ℝ)..1, f t*g t) - (∫ t in (0:ℝ)..1, f t)| ≤
      2*K*(1-3*(∫ t in (0:ℝ)..1, t^2*g t)) := by
  let c := ∫ t in (0:ℝ)..1, f t
  have hF (t : ℝ) : HasDerivAt (center f) (f t-c) t := by
    simpa only [one_mul] using! (intervalIntegral.integral_hasDerivAt_right
      (hf.intervalIntegrable 0 t) hf.aestronglyMeasurable.stronglyMeasurableAtFilter
      hf.continuousAt).sub ((hasDerivAt_id' t).mul_const c)
  have ht (t : ℝ) : HasDerivAt (fun u : ℝ => u*(1-u^2)) (1-3*t^2) t := by
    convert (hasDerivAt_id' t).mul ((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id' t).pow 2)) using 1
    simp only [Pi.sub_apply, Pi.pow_apply]
    ring
  have hc : Continuous (center f) := continuous_iff_continuousAt.mpr fun t => (hF t).continuousAt
  have hcg := hg.continuous
  have hdg := hg.continuous_deriv le_rfl
  have h₁ := ibp (h := fun t => f t-c) hg (by fun_prop) hF (by simp [center]) (by simp [center])
  have h₂ := ibp (h := fun t => 1-3*t^2) hg (by fun_prop) ht (by norm_num) (by norm_num)
  simp only [sub_mul] at h₁ h₂
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul, hn, mul_one] at h₁
  simp only [one_mul, mul_assoc] at h₂
  rw [intervalIntegral.integral_sub (hcg.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), hn, intervalIntegral.integral_const_mul] at h₂
  change |(∫ t in (0:ℝ)..1, f t*g t) - c| ≤ _
  rw [h₁, h₂, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    (intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_)
  intro t ht'
  rcases ht'.1.eq_or_lt with he|he
  · subst t
    simp [center]
  have hn' : 0 ≤ -deriv g t := by
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds he)]
    exact neg_nonneg.mpr hm.derivWithin_nonpos
  rw [abs_mul, abs_of_nonneg hn']
  refine (mul_le_mul_of_nonneg_right (center_bound hf hb ht') hn').trans_eq ?_
  ring

end Variation

namespace Section
variable {N k : ℕ} (S : Section N k)

theorem tilted_even_eq {f : ℝ → ℝ} (hf : Continuous f)
    (he : ∀ t ∈ Icc (-1:ℝ) 1, f (-t) = f t) (i : Fin N) {s : ℝ} (hs : 0 < s) :
    S.tilted s (fun x => f (x i)) = ∫ t in (0:ℝ)..1, f t * S.density s i t := by
  rw [tilted, ite_eq_right hs.ne']
  change Endpoint.tilted S.A.toEuclideanLin s i f = _
  rw [Endpoint.tilted_mean _ _ i hf.continuousOn]
  refine Endpoint.mean_even_on (hf.continuousOn.mul
    (Endpoint.profile_smooth _ _ i hs).continuous.continuousOn) ?_
  intro t ht
  rw [he t ht, Endpoint.profile_even _ _ i t]

theorem even_marginal_error {f : ℝ → ℝ} {K : ℝ} (hf : Continuous f)
    (he : ∀ t ∈ Icc (-1:ℝ) 1, f (-t) = f t)
    (hb : ∀ t ∈ Icc (-1:ℝ) 1, |f t| ≤ K) (i : Fin N) :
    |S.avg (fun x => f (x i)) - mean f| ≤ 2*K*S.Dcoord i := by
  have ht := S.tilted_limit (F := fun x => f (x i)) (by fun_prop)
  have hu := S.tilted_limit (F := fun x => x i ^ 2) (by fun_prop)
  have hD : S.Dcoord i = 1-3*S.avg (fun x => x i^2) := by
    rw [Dcoord, law_integral]
    rfl
  rw [hD]
  refine le_of_tendsto_of_tendsto (ht.sub_const _).abs
    ((tendsto_const_nhds.sub (hu.const_mul 3)).const_mul _) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hp : 0 < s := hs
  have hmean : mean f = (∫ t in (0:ℝ)..1, f t) := Endpoint.mean_even_on hf.continuousOn he
  simp only [hmean]
  rw [S.tilted_even_eq hf he i hp,
    S.tilted_even_eq (f := fun t => t^2) (by fun_prop) (fun t _ => neg_sq t) i hp]
  exact Variation.variation hf (fun t ht => hb t ⟨by linarith [ht.1], ht.2⟩)
    ((Endpoint.profile_smooth _ _ i hp).of_le (by simp))
    (profile_antitone _ hp i) (Endpoint.profile_norm _ _ i hp)

end Section

end CubeSections

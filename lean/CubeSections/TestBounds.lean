-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.FieldBounds
@[expose] public section
noncomputable section
namespace CubeSections.FieldDiv
open MeasureTheory Matrix Tangent Cutoff Set Real
open scoped ContDiff

variable {N k : ℕ} (S : Section N k)
variable {m₀ : ℝ} {g : Tests N}

theorem replace_on_interval {K : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2)
    (hK : 0 ≤ K) {b : Tests N} (hc : ∀ i, ContinuousOn (b i) Primitives.I)
    (hb : ∀ i t, t ∈ Primitives.I → |b i t| ≤ K) :
    |(∫ z, Weighted.tested (weight (S.X z)) (l S.A (weight (S.X z))) (val b (S.X z)) ∂S.law) -
       9/4 * ∑ i, S.ρ i^2 * Primitives.avg (fun t => Primitives.w t * b i t)| ≤
       K * replacementConstant m₀ * S.scale := by
  let c (t : ℝ) := max (-1) (min 1 t)
  have cc : Continuous c := by unfold c; fun_prop
  have hcl (t) : c t ∈ Primitives.I := ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have he (t) (ht : t ∈ Primitives.I) : c t = t := by
    unfold c
    rw [min_eq_right ht.2, max_eq_right ht.1]
  let B := fun i => b i ∘ c
  have hc' (i) : Continuous (B i) := (hc i).comp_continuous cc hcl
  have hval (x : Fin N → ℝ) (hx : ∀ i, |x i| < 1) : val b x = val B x :=
    funext fun i => congrArg (b i) (he _ (abs_le.mp (hx i).le)).symm
  have hi :
      (∫ z, Weighted.tested (weight (S.X z)) (l S.A (weight (S.X z))) (val b (S.X z)) ∂S.law) =
      (∫ z, Weighted.tested (weight (S.X z)) (l S.A (weight (S.X z))) (val B (S.X z)) ∂S.law) :=
    integral_congr_ae (S.ae_open.mono fun z hz => congrArg _ (hval _ hz))
  have ha (i) : Primitives.avg (fun t => Primitives.w t * b i t) =
      mean (fun t => (1-t^2)*B i t) := by
    unfold mean Primitives.avg
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    simp only [B, Function.comp_apply, he t ht, Primitives.w]
  simp_rw [hi, ha]
  exact S.uniform_replacement hm h₀ hK hc' (fun i t _ => hb i _ (hcl t))

theorem odd_test_bound (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) Primitives.I)
    (hd : ∀ i t, t ∈ Primitives.I → |Primitives.fieldDeriv (g i) t| ≤ 1) :
    |∫ z, oddTest S.A g (S.X z) ∂S.law| ≤ 3 * replacementConstant m₀ * S.scale := by
  have hc (i : Fin N) : ContinuousOn (oddScalar (g i)) Primitives.I := by
    have h : ContDiffOn ℝ 1 (fun t => Primitives.w t * g i t) Primitives.I :=
      (Primitives.w_smooth.of_le (by simp)).contDiffOn.mul ((hg i).of_le (by simp))
    exact (h.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) le_rfl).sub
      ((continuousOn_const.mul continuousOn_id).mul (hg i).continuousOn)
  have hb (i : Fin N) (t : ℝ) (ht : t ∈ Primitives.I) : |oddScalar (g i) t| ≤ 3 := by
    unfold oddScalar
    refine (abs_sub _ _).trans ?_
    have h₁ := Projection.test_bound ((hg i).differentiableOn (by simp)) (hd i) ht
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hd i t ht, mul_le_of_le_one_right
      (by positivity : 0 ≤ 2*|t|) h₁, abs_le.mpr ht]
  have hh := replace_on_interval S hm h₀ (by norm_num : (0:ℝ) ≤ 3) hc hb
  have hz (i) := avg_oddScalar ((hg i).of_le (by simp))
  simp only [hz, mul_zero, Finset.sum_const_zero, sub_zero] at hh
  exact hh

theorem even_test_bound (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) Primitives.I)
    (hd : ∀ i t, t ∈ Primitives.I → |Primitives.fieldDeriv (g i) t| ≤ 1) :
    |(∫ z, evenTest S.A g 0 (S.X z) ∂S.law) - evenLeading S.A g 0| ≤
      2 * replacementConstant m₀ * S.scale := by
  have hc (i : Fin N) : ContinuousOn (evenScalar 0 (g i)) Primitives.I := by
    have hi := (hg i).continuousOn
    unfold evenScalar Primitives.w
    fun_prop
  have hb (i : Fin N) (t : ℝ) (ht : t ∈ Primitives.I) : |evenScalar 0 (g i) t| ≤ 2 := by
    have h₁ := Projection.test_bound ((hg i).differentiableOn (by simp)) (hd i) ht
    rw [evenScalar, sub_zero, abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) h₁).trans
    exact abs_le.mpr ⟨by linarith [show 0 ≤ Primitives.w t from Inertia.w_nonneg (abs_le.mpr ht)],
      by linarith [show Primitives.w t ≤ 1 from Inertia.w_le_one t]⟩
  exact replace_on_interval S hm h₀ (by norm_num : (0:ℝ) ≤ 2) hc hb

end CubeSections.FieldDiv

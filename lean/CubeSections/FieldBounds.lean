-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.UniformReplace
public import CubeSections.FieldDiv
public import CubeSections.ReferenceField
public import CubeSections.Projection
@[expose] public section
noncomputable section
open Matrix MeasureTheory Set Filter Real
open scoped ContDiff Topology

namespace CubeSections
namespace FieldDiv
open Tangent Cutoff
variable {N k : ℕ} (S : Section N k)
variable {m₀ : ℝ} {g : Tests N}

def Mbound (m₀ : ℝ) := (2 / (1 - √(2*m₀)))^2
def crossBound (m₀ : ℝ) := √(Mbound m₀ * ReferenceField.energyConstant m₀)
def coupling (z : E (N-k)) :=
  Inertia.coupling (S.X z) (l S.A (weight (S.X z))) (Y S.A (S.X z))

lemma coupling_integrable (hm : S.m < 1/2) : Integrable (coupling S) S.law := by
  have hl := measurable_l S
  have hy := measurable_Y S
  have hx := S.measurable_X
  refine Inertia.coupling_integrable (X := S.X)
    (L := fun z => l S.A (weight (S.X z))) (Y := fun z => Y S.A (S.X z))
    (S.ae_open.mono fun _ h i => (h i).le)
    (S.ae_open.mono fun _ h => l_nonneg S.A (weight_nonneg (cube_sq h)))
    ?_ (S.M_integrable hm) (ReferenceField.integrable_Y_sq S hm)
  refine Measurable.aestronglyMeasurable ?_
  unfold Inertia.coupling Inertia.w
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_const.sub (((measurable_pi_apply i).comp hx).pow_const 2)).mul
      ((measurable_pi_apply i).comp hl)).mul ((measurable_pi_apply i).comp hy).abs

lemma coupling_bound (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    (∫ z, coupling S z ∂S.law) ≤ crossBound m₀ * S.scale := by
  have ht := hm.trans_lt h₀
  exact Inertia.coupling_bound (X := S.X) (L := fun z => l S.A (weight (S.X z)))
    (Y := fun z => Y S.A (S.X z)) (M := Mbound m₀)
    (T := ReferenceField.energyConstant m₀) (ρ := S.ρ) S.m_pos.le
    (S.ae_open.mono fun _ h i => (h i).le) (coupling_integrable S ht)
    (S.M_integrable ht) (ReferenceField.integrable_Y_sq S ht)
    (S.M_le_uniform hm h₀ (LinearIdentity.sum_Dcoord_sq_le S ht))
    (ReferenceField.smallmixed S hm h₀)

lemma bound_val (hg : ∀ i, ContDiffOn ℝ ∞ (g i) Primitives.I)
    (hd : ∀ i t, t ∈ Primitives.I → |Primitives.fieldDeriv (g i) t| ≤ 1)
    {x : Fin N → ℝ} (hx : ∀ i, |x i| < 1) (i : Fin N) : |val g x i| ≤ 1 :=
  Projection.test_bound ((hg i).differentiableOn (by simp)) (hd i) (abs_le.mp (hx i).le)

lemma oddCross_bound (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) Primitives.I)
    (hd : ∀ i t, t ∈ Primitives.I → |Primitives.fieldDeriv (g i) t| ≤ 1) :
    |∫ z, oddCross S.A g (S.X z) ∂S.law| ≤ crossBound m₀ * S.scale := by
  refine (Inertia.abs_integral_bound (coupling_integrable S (hm.trans_lt h₀)) ?_).trans
    (coupling_bound S hm h₀)
  filter_upwards [S.ae_open] with z hz
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  have hw := weight_nonneg (cube_sq hz)
  have hl := l_nonneg S.A hw
  simp only [abs_mul, abs_of_nonneg (hw i), abs_of_nonneg (hl i)]
  exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (abs_nonneg _) (hw i)) (hl i))
    (bound_val hg hd hz i)).trans_eq
    (by unfold Inertia.w weight; ring)

lemma evenCross_bound (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2)
    (hd : ∀ i t, t ∈ Primitives.I → |Primitives.fieldDeriv (g i) t| ≤ 1) :
    |∫ z, evenCross S.A g (S.X z) ∂S.law| ≤ crossBound m₀ * S.scale := by
  refine (Inertia.abs_integral_bound (coupling_integrable S (hm.trans_lt h₀)) ?_).trans
    (coupling_bound S hm h₀)
  filter_upwards [S.ae_open] with z hz
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  have hw := weight_nonneg (cube_sq hz)
  have hl := l_nonneg S.A hw
  simp only [abs_mul, abs_of_nonneg (hw i), abs_of_nonneg (hl i)]
  exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (hw i) (hl i)) (abs_nonneg _))
    (hd i _ (abs_le.mp (hz i).le))

lemma evenSquare_bound (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) Primitives.I)
    (hd : ∀ i t, t ∈ Primitives.I → |Primitives.fieldDeriv (g i) t| ≤ 1) :
    |∫ z, evenSquare S.A g (S.X z) ∂S.law| ≤ ReferenceField.energyConstant m₀ * S.scale := by
  have ht := hm.trans_lt h₀
  have hsmall : S.m ≤ √S.m := by
    nlinarith [Real.sq_sqrt S.m_pos.le, Real.sqrt_nonneg S.m, S.m_pos]
  refine (Inertia.abs_integral_bound (ReferenceField.integrable_Y_sq S ht) ?_).trans
    ((ReferenceField.smallmixed S hm h₀).trans ?_)
  · filter_upwards [S.ae_open] with z hz
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun i _ => ?_
    have hw := weight_nonneg (cube_sq hz) i
    simp only [abs_mul, abs_of_nonneg hw, abs_of_nonneg (sq_nonneg (Y S.A (S.X z) i))]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hw (bound_val hg hd hz i)) (sq_nonneg _)
  · rw [Section.scale, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsmall (ReferenceField.energyConstant_pos _).le) S.δ_pos.le

lemma lambdaY_bound (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) Primitives.I)
    (hd : ∀ i t, t ∈ Primitives.I → |Primitives.fieldDeriv (g i) t| ≤ 1) :
    |∫ z, lambdaY S.A g (S.X z) ∂S.law| ≤ 2 * (crossBound m₀ * S.scale) := by
  have ht := hm.trans_lt h₀
  refine (Inertia.abs_integral_bound ((coupling_integrable S ht).const_mul 2) ?_).trans ?_
  · filter_upwards [S.ae_open] with z hz
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    unfold coupling Inertia.coupling
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hw := weight_nonneg (cube_sq hz)
    have hl := l_nonneg S.A hw
    have h := Projection.Λ_entry (open_cube_posDef S.rows hz).isUnit hw (bound_val hg hd hz) i i
    rw [← sq, Real.sqrt_sq (mul_nonneg (hw i) (hl i))] at h
    rw [abs_mul, abs_mul, ← mul_assoc 2]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg _) (hz i).le).trans h) (abs_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (coupling_bound S hm h₀) (by norm_num)

end FieldDiv
end CubeSections

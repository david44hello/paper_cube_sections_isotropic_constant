-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.FieldEstimates
public import CubeSections.Polycoordinate
@[expose] public section
noncomputable section
namespace CubeSections.Replacement
open Matrix MeasureTheory Filter Real Tangent Projection
open scoped Matrix.Norms.Frobenius ContDiff

variable {N k : ℕ} (S : Section N k) {m₀ : ℝ} {g : Fin N → ℝ → ℝ}

def rConstant (m₀ : ℝ) := 2 * (2 / (1 - √(2*m₀)) + 1/2)^2

def lambdaConstant (m₀ : ℝ) :=
  98 * rConstant m₀ + 729/8 * (2 + 25 * FieldDiv.Mbound m₀)

lemma w_pos : ∀ᵐ z ∂S.law, ∀ i, 0 ≤ weight (S.X z) i :=
  S.ae_open.mono fun _ h => weight_nonneg (Cutoff.cube_sq h)

lemma w_le : ∀ᵐ z ∂S.law, ∀ i, weight (S.X z) i ≤ 1 :=
  Eventually.of_forall fun _ _ => sub_le_self _ (sq_nonneg _)

theorem r_integrable (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    Integrable (fun z => ‖R S.A (weight (S.X z)) - Rstar S.A (weight (S.X z))‖ ^ 2) S.law :=
  R_error_integrable S.rows (ReferenceField.measurable_weights S) (w_pos S) (w_le S)
    (S.J_integrable (hm.trans_lt h₀))

theorem r_bound (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    (∫ z, ‖R S.A (weight (S.X z)) - Rstar S.A (weight (S.X z))‖ ^ 2 ∂S.law) ≤
      rConstant m₀ * S.δ :=
  projreplace_R S (w_pos S) (w_le S) (S.J_integrable (hm.trans_lt h₀))
    (S.J_le_uniform hm h₀ (LinearIdentity.sum_Dcoord_sq_le S (hm.trans_lt h₀)))

theorem lambda_integrable (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) Primitives.I)
    (hd : ∀ i t, t ∈ Primitives.I → |Primitives.fieldDeriv (g i) t| ≤ 1) :
    Integrable (fun z => ‖Λ S.A (weight (S.X z)) (eval g (S.X z)) -
      Λstar S.A (weight (S.X z)) (eval g (S.X z)) 0‖^2) S.law := by
  refine Λ_eval_integrable S S.measurable_X S.ae_open (fun i => (hg i).continuousOn)
    ?_ (S.J_integrable (hm.trans_lt h₀))
  filter_upwards [S.ae_open] with z hz
  intro i
  rw [sub_zero]
  exact (FieldDiv.bound_val hg hd hz i).trans (by norm_num)

theorem lambda_bound (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) Primitives.I)
    (hd : ∀ i t, t ∈ Primitives.I → |Primitives.fieldDeriv (g i) t| ≤ 1)
    (hmean : ∀ i, Primitives.avg (fun t => Primitives.w t * g i t) = 0) :
    (∫ z, ‖Λ S.A (weight (S.X z)) (eval g (S.X z)) -
      Λstar S.A (weight (S.X z)) (eval g (S.X z)) 0‖^2 ∂S.law) ≤
      lambdaConstant m₀ * S.δ := by
  have hq := LinearIdentity.sum_Dcoord_sq_le S (hm.trans_lt h₀)
  have hM : 0 ≤ FieldDiv.Mbound m₀ := sq_nonneg _
  have hh : ∀ i, mean (weightedTest (g i)) = 0 * mean scalarWeight := by
    intro i
    rw [zero_mul]
    exact hmean i
  refine (projreplace_of_polycoordinate S (J := rConstant m₀) S.measurable_X S.ae_open
    (fun i => (hg i).of_le (by simp)) hd hh (S.J_integrable (hm.trans_lt h₀))
    (S.J_le_uniform hm h₀ hq) hM ?_).trans ?_
  · intro p hp he hb hder
    exact Polycoordinate.polycoordinate S hm h₀ (F_psd S.A) hp he hb hder
  · unfold lambdaConstant
    exact mul_le_mul_of_nonneg_right (by
      linarith only [mul_le_of_le_one_right hM (show S.m ≤ 1 by linarith)]) S.δ_pos.le

end CubeSections.Replacement

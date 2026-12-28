-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Inputs.Published
@[expose] public section
noncomputable section
open Real MeasureTheory
open scoped InnerProductSpace
namespace CubeSections.BL

open Filter Set
open scoped Topology

/-- The cumulative integral of a positive continuous probability density identifies
the real line with the open unit interval. -/
private theorem cdfIso (g : ℝ → ℝ) (hg : ∀ x, 0 < g x) (hc : Continuous g)
    (hi : Integrable g) (hm : (∫ x, g x) = 1) :
    ∃ F : ℝ ≃o Ioo (0 : ℝ) 1, ∀ x, HasDerivAt (fun t ↦ (F t : ℝ)) (g x) x := by
  let G : ℝ → ℝ := fun t ↦ ∫ x in Iic t, g x
  have hd (x : ℝ) : HasDerivAt G (g x) x := by
    have split : G = fun t ↦ (∫ u in x..t, g u) + G x := by
      funext t
      exact sub_eq_iff_eq_add.mp
        (intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn)
    rw [split]
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable x x)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const _
  have hmono := strictMono_of_hasDerivAt_pos hd hg
  have hcont : Continuous G := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  have hlo : Tendsto G atBot (𝓝 0) :=
    tendsto_integral_Iic_zero (f := g) (μ := volume) (a := id) tendsto_id
  have hhi : Tendsto G atTop (𝓝 1) := by
    rw [← hm]
    exact (aecover_Iic (b := id) tendsto_id).integral_tendsto_of_countably_generated hi
  let F : ℝ → Ioo (0 : ℝ) 1 := fun x ↦
    ⟨G x, hmono.lt_of_tendsto hlo x, hmono.gt_of_tendsto hhi x⟩
  have hF : StrictMono F := fun _ _ h ↦ hmono h
  have hsurj : Function.Surjective F := by
    intro y
    obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hcont
      (hlo.eventually_le_const y.property.1).exists
      (hhi.eventually_const_le y.property.2).exists
    exact ⟨x, Subtype.ext hx⟩
  exact ⟨hF.orderIsoOfSurjective F hsurj, hd⟩

/-- Increasing transport from the normalized density of `f` to the standard
Gaussian of density `exp (-π * x ^ 2)`, with its pointwise Jacobian identity. -/
theorem transport (f : ℝ → ℝ) (hf : ∀ t, 0 < f t) (hcont : Continuous f)
    (hint : Integrable f) :
    ∃ T a : ℝ → ℝ, StrictMono T ∧ (∀ t, 0 < a t) ∧ (∀ t, HasDerivAt T (a t) t) ∧
      ∀ t, f t = (∫ x, f x) * (exp (-π * (T t)^2) * a t) := by
  let m := ∫ x, f x
  have hm : 0 < m := integral_pos_of_integrable_nonneg_ne_zero hcont hint
    (fun t ↦ (hf t).le) (hf 0).ne'
  obtain ⟨F, hF⟩ := cdfIso (fun t ↦ f t / m) (fun t ↦ div_pos (hf t) hm)
    (hcont.div_const m) (hint.div_const m) (by rw [integral_div]; exact div_self hm.ne')
  obtain ⟨G, hG⟩ := cdfIso (fun t ↦ exp (-π * t ^ 2)) (fun _ ↦ exp_pos _)
    (by fun_prop) (integrable_exp_neg_mul_sq pi_pos)
    (by rw [integral_gaussian, div_self pi_pos.ne', sqrt_one])
  let T := F.trans G.symm
  let a := fun t ↦ (f t / m) / exp (-π * (T t) ^ 2)
  refine ⟨T, a, T.strictMono, fun t ↦ div_pos (div_pos (hf t) hm) (exp_pos _), ?_, ?_⟩
  · intro t
    refine HasDerivAt.of_comp_left T.continuous.continuousAt (hG (T t)) (hF t)
      (exp_pos _).ne' (Eventually.of_forall fun x ↦ ?_)
    exact congrArg Subtype.val (G.apply_symm_apply (F x))
  · intro t
    dsimp only [a]
    rw [mul_div_cancel₀ _ (exp_pos _).ne', mul_div_cancel₀ _ hm.ne']

end CubeSections.BL

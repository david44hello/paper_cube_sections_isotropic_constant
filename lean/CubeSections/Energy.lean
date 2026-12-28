-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Jensen
public import CubeSections.CombineBL
public import CubeSections.Deficit
public import CubeSections.VolumeLower
@[expose] public section
noncomputable section
namespace CubeSections.Energy
open Matrix MeasureTheory Real Tangent Filter

variable {N k : ℕ} (S : Section N k) (v : Fin N → ℝ → ℝ)

def Ux (z : E (N-k)) := U S.A (weight (S.X z))

def cost (z : E (N-k)) : ℝ := CombineBL.b S v z ⬝ᵥ (Ux S z)⁻¹ *ᵥ CombineBL.b S v z

theorem Ux_pos : ∀ᵐ z ∂S.law, (Ux S z).PosDef :=
  S.ae_open.mono fun _ hx => open_cube_posDef S.rows hx

theorem Ux_trace_integrable : Integrable (fun z => (Ux S z).trace) S.law := by
  simp_rw [Ux, U_trace]
  have h := S.X_cont
  exact S.integral_continuous (by unfold weight; fun_prop)

theorem Ux_trace_le : (∫ z, (Ux S z).trace ∂S.law) ≤ (k:ℝ) := by
  have he : (∫ _ : E (N-k), (k:ℝ) ∂S.law) = k := by simp
  refine le_trans ?_ he.le
  refine integral_mono (Ux_trace_integrable S) (integrable_const _) fun z => ?_
  rw [Ux, U_trace, ← S.sum_ρ]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_of_le_one_left (S.ρ_nonneg i) (sub_le_self _ (sq_nonneg _))

theorem cost_eq (z : E (N-k)) (hx : ∀ i, |S.X z i| < 1) :
    cost S v z =
      let y := Tangent.S S.A (weight (S.X z)) *ᵥ (fun i => v i (S.X z i))
      y ⬝ᵥ y := by
  dsimp only
  rw [S_form_eq S.A (weight_nonneg (fun i => by nlinarith [abs_lt.mp (hx i)]))]
  rfl

theorem cost_nonneg : ∀ᵐ z ∂S.law, 0 ≤ cost S v z := by
  filter_upwards [S.ae_open] with z hz
  rw [cost_eq S v z hz]
  exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

theorem measurable_of_moment {β : ℝ} (hβ : 0 < β)
    (hi : Integrable (CombineBL.Z S v β) S.law) : AEStronglyMeasurable (cost S v) S.law := by
  let f (z : E (N-k)) := 4*β * (log (CombineBL.Z S v β z) +
    log (Ux S z).det / 2 - (k:ℝ)/2 * log (π/β))
  have hm : AEMeasurable f S.law := by
    have hc : Continuous (fun x => (U S.A (weight x)).det) :=
      continuous_iff_continuousAt.mpr (fun x => (smooth_det_U S.A x).continuousAt)
    have hd : Measurable (fun z => (Ux S z).det) := hc.measurable.comp S.measurable_X
    have hz := hi.aemeasurable
    exact aemeasurable_const.mul ((hz.log.add
      (hd.log.div_const (2:ℝ)).aemeasurable).sub aemeasurable_const)
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [Ux_pos S] with z hz
  have hd := hz.det_pos
  change 4*β * (log (moment k β (Ux S z) (cost S v z)) +
    log (Ux S z).det / 2 - (k:ℝ)/2 * log (π/β)) = cost S v z
  rw [moment, Real.log_mul (by positivity) (exp_pos _).ne', Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_sqrt hd.le,
    Real.log_rpow (by positivity)]
  field_simp
  ring

/-- An upper estimate on the mean trace suffices. This avoids substituting
an unknown expectation into a logarithm. -/
theorem energy_bound {β C J : ℝ} (hBL : Published.GeometricBL) (hm : S.m ≤ 1/2)
    (hv : ∀ i, Measurable (v i)) (ho : ∀ i u, v i (-u) = -v i u)
    (hb : ∀ i u, |v i u| ≤ |u|) (hβ : 0 < β) (hc : 0 < C) (hj : 0 < J)
    (ht : (∫ z, (Ux S z).trace ∂S.law) ≤ C*k)
    (hint : ∀ i, 0 < S.ρ i → Integrable (SecondBL.scaled S (fun j => FirstBL.F (1-S.ρ j) β) i))
    (hbound : ∀ i, 0 < S.ρ i →
      (∫ t, SecondBL.scaled S (fun j => FirstBL.F (1-S.ρ j) β) i t) ≤ J) :
    Integrable (cost S v) S.law ∧ (∫ z, cost S v z ∂S.law) ≤
      2*β*(k - S.logVol + k * log (C*β*J^2/π)) := by
  let r := S.vol / 2^(N-k)
  have hr : 0 < r := div_pos S.vol_pos (by positivity)
  have ha : 0 < cap k r J := by unfold cap; positivity
  obtain ⟨hi,he⟩ := CombineBL.gaussian_moment S v hBL hm hv ho hb hβ hj hint hbound
  have he' : (∫ z, CombineBL.Z S v β z ∂S.law) ≤ cap k r J := by
    rw [cap, show r⁻¹ = (2:ℝ)^(N-k)/S.vol by unfold r; rw [inv_div]]
    exact he
  have h := Energy.average hβ hc ha (Ux_pos S) (Ux_trace_integrable S) ht
    (cost_nonneg S v) (measurable_of_moment S v hβ hi) hi he'
  rw [cap_log hβ hc hj hr] at h
  exact h

theorem strict_volume_ratio (hm : S.m ≤ 0.006) : 0.622*k < S.logVol := by
  linarith only [S.volume_small hm, mul_lt_mul_of_pos_left LogBounds.leading S.k_pos, S.k_pos]

end CubeSections.Energy

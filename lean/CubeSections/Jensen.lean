-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Covariance
public import CubeSections.LogBounds
@[expose] public section
noncomputable section
open Matrix Real MeasureTheory Set
namespace CubeSections.Energy
variable {k : ℕ}

/-- The supporting line of log evaluated at C, applied to each eigenvalue. -/
lemma det_upper {U : Matrix (Fin k) (Fin k) ℝ} (hU : U.PosDef) {C : ℝ} (hc : 0 < C) :
    log U.det ≤ U.trace / C - k + k*log C := by
  have ht := logdet_upper (hU.smul (inv_pos.mpr hc))
  rw [Matrix.trace_smul, smul_eq_mul, Matrix.det_smul, Fintype.card_fin,
    Real.log_mul (by positivity) hU.det_pos.ne', Real.log_pow, Real.log_inv,
    ← div_eq_inv_mul] at ht
  linarith

def moment (k : ℕ) (β : ℝ) (U : Matrix (Fin k) (Fin k) ℝ) (e : ℝ) : ℝ :=
  (π / β)^((k:ℝ)/2) * (√U.det)⁻¹ * exp (e/(4*β))

/-- Use the two supporting lines before integrating, so no assumption about
integrability of log det is needed. -/
lemma pointwise {β C A e : ℝ} (hβ : 0 < β) (hc : 0 < C) (ha : 0 < A)
    {U : Matrix (Fin k) (Fin k) ℝ} (hU : U.PosDef) :
    e / (2*β) ≤ 2*(moment k β U e / A - 1) + (U.trace/C - k) +
      (2*log A + k*log C - k*log (π/β)) := by
  have hd := hU.det_pos
  have hz : 0 < moment k β U e := by unfold moment; positivity
  have hu := Real.log_le_sub_one_of_pos (div_pos hz ha)
  rw [Real.log_div hz.ne' ha.ne'] at hu
  have he : log (moment k β U e) =
      k/2 * log (π/β) - log U.det/2 + e/(4*β) := by
    rw [moment, Real.log_mul (by positivity) (exp_pos _).ne', Real.log_exp,
      Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_sqrt hd.le,
      Real.log_rpow (by positivity)]
    ring
  rw [he] at hu
  have hr : e/(2*β) = 2*(e/(4*β)) := by ring
  linarith only [hr, hu, det_upper hU hc]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma average {β C A : ℝ} (hβ : 0 < β) (hc : 0 < C) (ha : 0 < A)
    {U : Ω → Matrix (Fin k) (Fin k) ℝ} {e : Ω → ℝ}
    (hU : ∀ᵐ x ∂μ, (U x).PosDef)
    (hi : Integrable (fun x => (U x).trace) μ)
    (ht : (∫ x, (U x).trace ∂μ) ≤ C*k)
    (hn : ∀ᵐ x ∂μ, 0 ≤ e x)
    (hm : AEStronglyMeasurable e μ)
    (hz : Integrable (fun x => moment k β (U x) (e x)) μ)
    (he : (∫ x, moment k β (U x) (e x) ∂μ) ≤ A) :
    Integrable e μ ∧ (∫ x, e x ∂μ) ≤ 2*β*(2*log A + k*log C - k*log (π/β)) := by
  let Z := fun x => moment k β (U x) (e x)
  let R := 2*log A + k*log C - k*log (π/β)
  let f := fun x => e x / (2*β)
  let g := fun x => 2*(Z x/A - 1) + ((U x).trace/C - k) + R
  have ih₁ : Integrable (fun x => Z x/A - 1) μ := (hz.div_const A).sub (integrable_const 1)
  have ih₂ : Integrable (fun x => (U x).trace/C - k) μ := (hi.div_const C).sub (integrable_const _)
  have ih₃ : Integrable g μ := ((ih₁.const_mul 2).add ih₂).add (integrable_const R)
  have hp : ∀ᵐ x ∂μ, f x ≤ g x := hU.mono fun _ hx => pointwise hβ hc ha hx
  have ib : Integrable f μ := by
    have hf : AEStronglyMeasurable f μ := by
      simp only [f, div_eq_mul_inv]
      exact hm.mul aestronglyMeasurable_const
    refine ih₃.mono' hf ?_
    filter_upwards [hp, hn] with x hx hnx
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f x from div_nonneg hnx (by positivity))]
    exact hx
  have hb := integral_mono_ae ib ih₃ hp
  have hr : (∫ x, g x ∂μ) ≤ R := by
    unfold g
    have hi₄ : Integrable (fun x => 2*(Z x/A - 1) + ((U x).trace/C - k)) μ :=
      (ih₁.const_mul 2).add ih₂
    rw [integral_add hi₄ (integrable_const _),
      integral_add (ih₁.const_mul 2) ih₂, integral_const_mul,
      integral_sub (hz.div_const A) (integrable_const _),
      integral_sub (hi.div_const C) (integrable_const _), integral_div, integral_div]
    simp only [integral_const, probReal_univ, one_smul]
    have ht' := (div_le_iff₀ hc).mpr (show (∫ x, (U x).trace ∂μ) ≤ k * C by rwa [mul_comm])
    have he' := (div_le_one ha).mpr he
    linarith
  constructor
  · have hfg : e = fun x => f x * (2*β) := by
      funext x
      exact (div_mul_cancel₀ _ (by positivity : 2*β ≠ 0)).symm
    rw [hfg]
    exact ib.mul_const _
  · have hle := hb.trans hr
    unfold f at hle
    rw [integral_div, div_le_iff₀ (by positivity)] at hle
    rw [mul_comm]
    exact hle

def cap (k : ℕ) (ratio J : ℝ) : ℝ := ratio⁻¹ * exp ((k:ℝ)/2) * J^k

lemma cap_log {β C J r : ℝ} (hβ : 0 < β) (hc : 0 < C) (hj : 0 < J) (hr : 0 < r) :
    2*log (cap k r J) + k*log C - k*log (π/β) =
      k - 2*log r + k * log (C*β*J^2/π) := by
  rw [cap, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_inv,
    Real.log_div Real.pi_pos.ne' hβ.ne', Real.log_div (by positivity) Real.pi_pos.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_mul hc.ne' hβ.ne', Real.log_pow]
  push_cast
  ring

lemma coarse_log : Real.log (4*π) < 2.6 := by
  have hl : 4 * π < exp 2.6 := by
    rw [show (2.6:ℝ) = 1 + 1 + 0.6 by norm_num, exp_add, exp_add]
    have hb : (2.71:ℝ) < exp 1 := by linarith [exp_one_gt_d9]
    have h₃ : (1.74:ℝ) ≤ exp 0.6 := by
      have h1 := Real.add_one_le_exp (0.15:ℝ)
      have h2 : 1.3225 ≤ exp 0.3 := by
        rw [show (0.3:ℝ) = 0.15 + 0.15 by norm_num, exp_add]; nlinarith
      rw [show (0.6:ℝ) = 0.3 + 0.3 by norm_num, exp_add]; nlinarith
    have hu := mul_le_mul (mul_self_le_mul_self (by norm_num) hb.le) h₃
      (by norm_num) (mul_self_nonneg _)
    linarith [Real.pi_lt_d4]
  exact (Real.log_lt_iff_lt_exp (by positivity)).mpr hl

lemma sharp_log : log (0.668*0.15*7.62^2/π) < 0.621 := by
  apply lt_trans _ LogBounds.energy_log
  apply Real.log_lt_log (by positivity)
  rw [div_lt_iff₀ Real.pi_pos]
  linarith [Real.pi_gt_d4]

end CubeSections.Energy

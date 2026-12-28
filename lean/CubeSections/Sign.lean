-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Energy
public import CubeSections.SharpEnergy
public import CubeSections.EnergyTail
public import CubeSections.MixBounds
public import CubeSections.Mixed
public import CubeSections.Expansion
@[expose] public section
noncomputable section
namespace CubeSections
open MeasureTheory Real Matrix
namespace Energy
variable {N k : ℕ} (S : Section N k) (v : Fin N → ℝ → ℝ)

/-- Lemma 4.1, the bound for measurable odd coordinate contractions
when the largest squared normal projection m is at most 1/2. -/
theorem general (hBL : Published.GeometricBL) (hV : Published.Vaaler)
    (hm : S.m ≤ 1/2) (hv : ∀ i, Measurable (v i))
    (ho : ∀ i u, v i (-u) = -v i u) (hb : ∀ i u, |v i u| ≤ |u|) :
    Integrable (cost S v) S.law ∧ (∫ z, cost S v z ∂S.law) ≤ 3.6 * k := by
  have h := energy_bound S v hBL hm hv ho hb
    (show (0:ℝ) < 0.5 by norm_num) (show (0:ℝ) < 1 by norm_num)
    (show 0 < π * √8 by positivity) (by simpa using Ux_trace_le S)
    (fun i hi => EnergyTail.integrable_coarse hi ((S.ρ_le_m i).trans hm))
    (fun i hi => EnergyTail.J_le hi ((S.ρ_le_m i).trans hm))
  have hv₀ : 0 ≤ S.logVol :=
    mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div (by positivity)).mpr (hV S)))
  have he : 1*0.5*(π*√8)^2/π = 4*π := by
    rw [mul_pow, sq_sqrt (by norm_num)]
    field_simp
    ring
  refine ⟨h.1, h.2.trans ?_⟩
  rw [he]
  linarith only [hv₀, mul_lt_mul_of_pos_left coarse_log S.k_pos]

/-- Lemma 4.1, sharper bound for measurable odd coordinate contractions
when m ≤ 0.006 and D = N−3 tr C is less than 2k/5. -/
theorem sharp (hBL : Published.GeometricBL)
    (hm : S.m ≤ 0.006) (hd : S.D < 0.4*k) (hv : ∀ i, Measurable (v i))
    (ho : ∀ i u, v i (-u) = -v i u) (hb : ∀ i u, |v i u| ≤ |u|) :
    Integrable (cost S v) S.law ∧ (∫ z, cost S v z ∂S.law) ≤ 0.30 * k := by
  have ht : (∫ z, (Ux S z).trace ∂S.law) ≤ 0.668*k := by
    refine (S.trace_U_upper hd).trans ?_
    linarith only [S.k_pos, mul_le_mul_of_nonneg_right hm S.k_pos.le]
  have h := energy_bound S v hBL (by linarith) hv ho hb
    (show (0:ℝ) < 0.15 by norm_num) (show (0:ℝ) < 0.668 by norm_num)
    (show (0:ℝ) < 7.62 by norm_num) ht
    (fun i hi => SharpEnergy.sharp_integrable hi ((S.ρ_le_m i).trans hm))
    (fun i hi => SharpEnergy.sharp_J_le hi ((S.ρ_le_m i).trans hm))
  refine ⟨h.1, h.2.trans ?_⟩
  linarith only [strict_volume_ratio S hm, mul_lt_mul_of_pos_left sharp_log S.k_pos, S.k_pos]

theorem energy_eq_cost (d : Fin N → ℝ) :
    MixBounds.energy S d = ∫ z, cost S (fun i u => d i*u) z ∂S.law := by
  rw [MixBounds.energy_eq]
  apply integral_congr_ae
  filter_upwards with z
  have he : diagonal d *ᵥ S.X z = fun i => d i * S.X z i := by
    funext i
    rw [Matrix.mulVec_diagonal]
  dsimp only
  rw [he]
  rfl

theorem sharp_diagonal (hBL : Published.GeometricBL) (hm : S.m ≤ 0.006)
    (hd : S.D < 0.4*k) (d : Fin N → ℝ) (hq : ∀ i, |d i| ≤ 1) :
    MixBounds.energy S d ≤ 0.30*k := by
  rw [energy_eq_cost]
  exact (sharp S _ hBL hm hd (fun i => by fun_prop) (fun i u => mul_neg _ _)
    (fun i u => by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hq i))).2

theorem coarse_identity (hBL : Published.GeometricBL) (hV : Published.Vaaler)
    (hm : S.m ≤ 1/2) : MixBounds.energy S 1 ≤ 3.6*k := by
  rw [energy_eq_cost]
  exact (general S _ hBL hV hm (fun i => by fun_prop) (fun i u => mul_neg _ _)
    (fun i u => by simp)).2

end Energy

/-- Explicit inertia lower estimate in the proof of Theorem 1.1. -/
theorem Section.small_inertia {N k : ℕ} (S : Section N k)
    (hBL : Published.GeometricBL) (hm : S.m ≤ 0.006) :
    (0.4 - 3.38*S.m)*k ≤ S.D := by
  by_cases hd : S.D < 0.4*k
  · have hm' : S.m < 1/2 := by linarith
    have hid := Energy.sharp_diagonal S hBL hm hd 1 (fun _ => by simp)
    have hq := Energy.sharp_diagonal S hBL hm hd _ (MixBounds.q_le S)
    exact Mixed.coarse S.k_pos S.m_pos hm (S.M_le_trace hm') (by linarith [(S.inverse_trace hm').1])
      (S.trace_U_upper hd) (MixBounds.a_nonneg S) (MixBounds.a_sq_le S hid)
      (MixBounds.sharp_mixed S hm' hq) (S.inertia_bound hm')
  · linarith only [hd, mul_pos S.m_pos S.k_pos]

/-- Theorem 1.1. For maximum squared normal projection at most 0.006,
the scaled gap G = 2(N−k) log(1/(√12 L)) exceeds k/500. -/
theorem sign (hBL : Published.GeometricBL) : Sign := by
  intro N k S hm
  exact S.sign_of_lower_bounds hm S.trace_bound (S.volume_small hm) (S.small_inertia hBL hm)

theorem Section.isotropic_strict {N k : ℕ} (S : Section N k)
    (hBL : Published.GeometricBL) (hm : S.m ≤ 0.006) : S.isotropic < 1 / √12 := by
  have h := sign hBL S hm
  have hp : 0 < S.G := lt_trans (div_pos S.k_pos (by norm_num)) h
  rw [S.gap_isotropic] at hp
  have hl := pos_of_mul_pos_right hp (by positivity)
  have hi : 0 < S.isotropic := by
    have hv := S.vol_pos
    have hd := S.cov_posDef.det_pos
    unfold isotropic
    positivity
  have h1 := (Real.log_pos_iff (by positivity)).mp hl
  rw [one_lt_div (by positivity)] at h1
  rw [lt_div_iff₀ (by positivity)]
  rwa [mul_comm]

end CubeSections

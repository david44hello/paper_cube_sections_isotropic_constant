-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeSections.Analysis

@[expose] public section

noncomputable section

namespace CubeSections.HeatPeak

open Set Filter MeasureTheory
open scoped Topology

/-! The positive-time heat identity in §2, for a continuous exponent on a
compact set of positive volume. We first differentiate the exponential integral
in a real parameter, then substitute `-1 / (2 * s)`. This also gives the limit
at infinity from continuity at parameter zero. -/

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

def mass (K : Set (E d)) (f : E d → ℝ) (s : ℝ) : ℝ :=
  ∫ x in K, Real.exp (-f x / (2 * s))

def J (K : Set (E d)) (f : E d → ℝ) (k s : ℝ) : ℝ :=
  k / s - (∫ x in K, Real.exp (-f x / (2 * s)) * f x) / mass K f s / s ^ 2

def H (K : Set (E d)) (f : E d → ℝ) (k s : ℝ) : ℝ :=
  2 * Real.log (mass K f s / volume.real K) +
    k * (Real.log (s + 1 / 3) - Real.log s)

variable {K : Set (E d)} {f : E d → ℝ}

/-- Positivity needs no sign condition on the exponent. -/
theorem mass_pos (hK : IsCompact K) (hvol : 0 < volume.real K) (hf : Continuous f) (s : ℝ) :
    0 < mass K f s := by
  have : NeZero (volume K) :=
    ⟨(measureReal_ne_zero_iff hK.measure_lt_top.ne).mp hvol.ne'⟩
  unfold mass
  apply integral_exp_pos
  exact ContinuousOn.integrableOn_compact hK (by fun_prop)

/-- Differentiation under the integral sign for a linear parameter in the exponent.
Compactness gives a single bound for the derivative over a neighborhood of `t`. -/
theorem hasDerivAt_exp_integral (hK : IsCompact K) (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ x in K, Real.exp (u * f x))
      (∫ x in K, Real.exp (t * f x) * f x) t := by
  let F (u : ℝ) (x : E d) := Real.exp (u * f x)
  let D (u : ℝ) (x : E d) := F u x * f x
  have hF : ∀ u, Continuous (F u) := by intro u; unfold F; fun_prop
  have hD : Continuous (fun p : ℝ × E d => D p.1 p.2) := by unfold D F; fun_prop
  have hI : Icc (t - 1) (t + 1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod hK).exists_bound_of_continuousOn
    hD.continuousOn
  have hbound : ∀ᵐ x ∂volume.restrict K, ∀ u ∈ Icc (t - 1) (t + 1), ‖D u x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact fun u hu => hC (u, x) ⟨hu, hx⟩
  have hdiff : ∀ᵐ x ∂volume.restrict K, ∀ u ∈ Icc (t - 1) (t + 1),
      HasDerivAt (fun r => F r x) (D u x) u := by
    filter_upwards with x
    intro u _
    simpa only [F, D, one_mul] using ((hasDerivAt_id' u).mul_const (f x)).exp
  have hCint : IntegrableOn (fun _ => C) K := integrableOn_const hK.measure_lt_top.ne
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict K) (F := F) (F' := D) (bound := fun _ => C)
    hI (Eventually.of_forall fun u => (hF u).aestronglyMeasurable)
    ((hF t).continuousOn.integrableOn_compact hK)
    ((hF t).mul hf).aestronglyMeasurable hbound hCint hdiff).2

private theorem time_mul (r b : ℝ) : -1 / (2 * r) * b = -b / (2 * r) := by ring

theorem hasDerivAt_mass (hK : IsCompact K) (hf : Continuous f) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (mass K f)
      ((∫ x in K, Real.exp (-f x / (2 * s)) * f x) / (2 * s ^ 2)) s := by
  have h : HasDerivAt (fun r : ℝ => -1 / (2 * r)) (1 / (2 * s ^ 2)) s := by
    convert (hasDerivAt_const s (-1 : ℝ)).div ((hasDerivAt_id' s).const_mul 2)
      (by dsimp; positivity) using 1
    field_simp
    ring
  have hd := (hasDerivAt_exp_integral hK hf (-1 / (2 * s))).comp s h
  unfold mass
  simpa only [Function.comp_def, time_mul, mul_one_div] using hd

theorem tendsto_mass_atTop (hK : IsCompact K) (hf : Continuous f) :
    Tendsto (mass K f) atTop (𝓝 (volume.real K)) := by
  have ht : Tendsto (fun s : ℝ => -1 / (2 * s)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  have h := (hasDerivAt_exp_integral hK hf 0).continuousAt.tendsto.comp ht
  unfold mass
  simpa only [Function.comp_def, time_mul, zero_mul, Real.exp_zero, setIntegral_const, smul_eq_mul,
    mul_one] using h

/-- Derivative of twice the logarithm of the normalized peak on positive times. -/
theorem hasDerivAt_H (hK : IsCompact K) (hvol : 0 < volume.real K) (hf : Continuous f)
    (k : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (H K f k) (k / (s + 1 / 3) - J K f k s) s := by
  have hp := mass_pos hK hvol hf s
  have hm := ((hasDerivAt_mass hK hf hs).div_const (volume.real K)).log (div_pos hp hvol).ne'
  have hl := (((hasDerivAt_id' s).add_const (1 / 3)).log (by dsimp; positivity)).sub
    (Real.hasDerivAt_log hs.ne')
  unfold J
  convert (hm.const_mul 2).add (hl.const_mul k) using 1
  · rfl
  field_simp
  ring

/-- The two divergent logarithms are combined before taking the limit. -/
theorem tendsto_log_sub_log_atTop (c : ℝ) :
    Tendsto (fun s : ℝ => Real.log (s + c) - Real.log s) atTop (𝓝 0) := by
  have hr : Tendsto (fun s : ℝ => 1 + c / s) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at hr
  have h := hr.log one_ne_zero
  rw [Real.log_one] at h
  refine h.congr' ?_
  filter_upwards [Ioi_mem_atTop (max 0 (-c))] with s hs
  have hs' : 0 < s := (le_max_left _ _).trans_lt hs
  have hsc : 0 < s + c := by linarith [(le_max_right 0 (-c)).trans_lt hs]
  rw [← Real.log_div hsc.ne' hs'.ne', add_div, div_self hs'.ne']

/-- The normalized log peak tends to zero at large smoothing times. -/
theorem tendsto_H_atTop (hK : IsCompact K) (hvol : 0 < volume.real K) (hf : Continuous f)
    (k : ℝ) : Tendsto (H K f k) atTop (𝓝 0) := by
  have hm : Tendsto (fun s => mass K f s / volume.real K) atTop (𝓝 1) := by
    simpa only [div_self hvol.ne'] using (tendsto_mass_atTop hK hf).div_const (volume.real K)
  unfold H
  simpa only [Real.log_one, mul_zero, add_zero] using
    ((hm.log one_ne_zero).const_mul 2).add ((tendsto_log_sub_log_atTop (1 / 3)).const_mul k)

end CubeSections.HeatPeak

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Prekopa
public import CubeSections.Slice
public import CubeSections.Endpoint
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real
open scoped NNReal ENNReal
namespace CubeSections

variable {N : ℕ}

theorem cube_convex : Convex ℝ (cube N) := by
  intro x hx y hy a b ha hb hab i
  change |a * x i + b * y i| ≤ 1
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  linarith only [hab, mul_le_mul_of_nonneg_left (hx i) ha, mul_le_mul_of_nonneg_left (hy i) hb]

private def factor (f : E N → ℝ) (x : E N) :=
  ENNReal.ofReal ((cube N).indicator (fun v => exp (f v)) x)

private lemma integral_factor {f : E N → ℝ} (hf : Continuous f) :
    ∫⁻ x, factor f x = ENNReal.ofReal (∫ x in cube N, exp (f x)) := by
  have hi : Integrable ((cube N).indicator (fun x => exp (f x))) :=
    ((Real.continuous_exp.comp hf).continuousOn.integrableOn_compact
    (cube_compact (d := N))).integrable_indicator
    cube_closed.measurableSet
  rw [← integral_indicator cube_closed.measurableSet,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun x =>
      indicator_nonneg (fun y _ => (exp_pos _).le) x))]
  rfl

theorem integral_exp_combo {f g h : E N → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (he : (∫ x in cube N, exp (f x)) = ∫ x in cube N, exp (g x))
    (hc : ∀ x y, f x * a + g y * b ≤ h (a • x + b • y)) :
    (∫ x in cube N, exp (f x)) ≤ ∫ x in cube N, exp (h x) := by
  let α : ℝ≥0 := ⟨a,ha.le⟩
  let β : ℝ≥0 := ⟨b,hb.le⟩
  have hp : α + β = 1 := by ext; exact hab
  have hm {u : E N → ℝ} (hu : Continuous u) : Measurable (factor u) :=
    ((Real.continuous_exp.comp hu).measurable.indicator cube_closed.measurableSet).ennreal_ofReal
  have hstep (x y : E N) : factor f x ^ a * factor g y ^ b ≤ factor h (a • x + b • y) := by
    by_cases hx : x ∈ cube N
    · by_cases hy : y ∈ cube N
      · have hz := cube_convex hx hy ha.le hb.le hab
        unfold factor
        rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hz,
          ENNReal.ofReal_rpow_of_nonneg (exp_pos _).le ha.le,
          ENNReal.ofReal_rpow_of_nonneg (exp_pos _).le hb.le, ← exp_mul, ← exp_mul,
          ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
        exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (hc x y))
      · simp [factor, indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hb]
    · simp [factor, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos ha]
  have hpl := Brunn.prekopaLeindler_space (a := α) (b := β) ha hb hp N
    (factor f) (factor g) (factor h) (hm hf) (hm hg) (hm hh) hstep
  rw [integral_factor hf, integral_factor hg, integral_factor hh, ← he,
    show (α:ℝ) = a by rfl, show (β:ℝ) = b by rfl,
    ← ENNReal.rpow_add_of_nonneg _ _ ha.le hb.le, hab, ENNReal.rpow_one] at hpl
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => (exp_pos _).le)).mp hpl

theorem sq_norm_combo {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x y : V) :
    ‖a • x + b • y‖^2 ≤ ‖x‖^2 * a + ‖y‖^2 * b := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ha, abs_of_nonneg hb]
  have hp := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))
  linarith only [hp, congrArg (fun t => t * (‖x‖^2*a + ‖y‖^2*b)) hab]

theorem antitone_of_even_peak {P : ℝ → E N → ℝ} (hf : ∀ t, Continuous (P t))
    (he : ∀ t, (∫ x in cube N, exp (P t x)) = ∫ x in cube N, exp (P (-t) x))
    (hc : ∀ t a b : ℝ, 0 < a → 0 < b → a+b=1 → ∀ x y,
      P t x * a + P (-t) y * b ≤ P (a*t+b*(-t)) (a • x + b • y)) :
    AntitoneOn (fun t => ∫ x in cube N, exp (P t x)) (Ici 0) := by
  intro u hu t ht hut
  rcases hut.eq_or_lt with rfl|h
  · exact le_rfl
  have hu' : 0 ≤ u := hu
  have ht' := hu'.trans_lt h
  let a := (t+u)/(2*t)
  let b := (t-u)/(2*t)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := div_pos (sub_pos.mpr h) (by positivity)
  have hab : a+b=1 := by unfold a b; field_simp; ring
  have heq : a*t + b*(-t) = u := by unfold a b; field_simp; ring
  have hm := integral_exp_combo (hf t) (hf (-t)) (hf _) ha hb hab (he t) (hc t a b ha hb hab)
  rw [heq] at hm
  exact hm

open Endpoint in
theorem profile_antitone {k : ℕ} (A : E N →ₗ[ℝ] E k) {s : ℝ} (hs : 0 < s) (i : Fin N) :
    AntitoneOn (profile A s i) (Ici 0) := by
  let P (t : ℝ) (x : E N) := -‖A (put i x t)‖^2/(2*s)
  have hf (t : ℝ) : Continuous (P t) := by
    have hp : Continuous (fun x : E N => put i x t) :=
      (put_cont i).comp (by fun_prop : Continuous (fun x : E N => (t,x)))
    have hA := A.continuous_of_finiteDimensional
    unfold P
    fun_prop
  have he (t : ℝ) : (∫ x in cube N, exp (P t x)) = ∫ x in cube N, exp (P (-t) x) := by
    exact (div_left_inj₀ (mass_positive A s).ne').mp (profile_even A s i t).symm
  have hc (t a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (x y : E N) :
      P t x * a + P (-t) y * b ≤ P (a*t+b*(-t)) (a • x + b • y) := by
    unfold P
    rw [put_add, put_smul, put_smul, map_add, map_smul, map_smul]
    field_simp
    linarith only [sq_norm_combo ha.le hb.le hab (A (put i x t)) (A (put i y (-t)))]
  intro u hu t ht hut
  exact div_le_div_of_nonneg_right (antitone_of_even_peak hf he hc hu ht hut) (mass_positive A s).le

end CubeSections

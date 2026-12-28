-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Analysis
@[expose] public section
noncomputable section
namespace CubeSections.Convolution
open MeasureTheory Real Filter Set
open scoped Topology

lemma sinh_scale {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    sinh (u*x) ≤ u * sinh x := by
  have h : ConvexOn ℝ (Ici 0) sinh := by
    refine convexOn_of_deriv2_nonneg' (convex_Ici _) Real.differentiable_sinh.differentiableOn ?_ ?_
    · rw [Real.deriv_sinh]
      exact Real.differentiable_cosh.differentiableOn
    · intro t ht
      change 0 ≤ deriv (deriv sinh) t
      rw [Real.deriv_sinh, Real.deriv_cosh]
      exact Real.sinh_nonneg_iff.mpr ht
  simpa [smul_eq_mul] using h.2 (show x ∈ Ici (0:ℝ) from hx) (show (0:ℝ) ∈ Ici 0 from le_rfl)
    hu (sub_nonneg.mpr hu') (show u + (1-u) = 1 by ring)

def kernel (p z : ℝ) := exp (-p*z^2/2)

lemma kernel_even (p : ℝ) : Function.Even (kernel p) := by
  intro t
  simp [kernel]

lemma difference (p u d : ℝ) :
    kernel p (d-u) - kernel p (d+u) = 2 * exp (-p*(d^2+u^2)/2) * sinh (u*(p*d)) := by
  rw [Real.sinh_eq]
  unfold kernel
  have he : -p*(d-u)^2/2 = -p*(d^2+u^2)/2 + u*(p*d) := by ring
  have he' : -p*(d+u)^2/2 = -p*(d^2+u^2)/2 + -(u*(p*d)) := by ring
  rw [he, he', Real.exp_add, Real.exp_add]
  ring

lemma kernel_comparison {p u d : ℝ} (hp : 0 < p) (hu : 0 < u) (hu' : u ≤ 1) (hd : 0 ≤ d) :
    kernel p (d-u) - kernel p (d+u) ≤
      (kernel p (d-1) - kernel p (d+1)) * (u*exp ((1-u^2)*p/2)) := by
  rw [difference, difference, one_mul]
  refine (mul_le_mul_of_nonneg_left (sinh_scale (mul_nonneg hp.le hd) hu.le hu') (by positivity)).trans_eq ?_
  rw [show -p*(d^2+u^2)/2 = -p*(d^2+1^2)/2 + (1-u^2)*p/2 by ring, exp_add]
  ring

lemma kernel_integrable {p : ℝ} (hp : 0 < p) : Integrable (kernel p) := by
  have he : kernel p = (fun z : ℝ => exp (-(p/2)*z^2)) := by
    funext z
    unfold kernel
    congr 1
    ring
  rw [he]
  exact integrable_exp_neg_mul_sq (by positivity)

variable {p : ℝ} {h : ℝ → ℝ}

def conv (p : ℝ) (h : ℝ → ℝ) (t : ℝ) := ∫ z : ℝ, kernel p z * h (t+z)
def term (p : ℝ) (h : ℝ → ℝ) (t d : ℝ) := kernel p (d-t) * (-deriv h d)
def symmTerm (p : ℝ) (h : ℝ → ℝ) (t d : ℝ) := term p h t d + term p h t (-d)

lemma conv_deriv (hp : 0 < p) (hc : ContDiff ℝ 1 h) {B : ℝ}
    (hb : ∀ t, |h t| ≤ B ∧ |deriv h t| ≤ B) (t : ℝ) :
    HasDerivAt (conv p h) (∫ z : ℝ, kernel p z * deriv h (t+z)) t := by
  have hk : Continuous (kernel p) := by unfold kernel; fun_prop
  have hh := hc.continuous
  have hd := hc.continuous_deriv le_rfl
  have hi (y : ℝ) : Integrable (fun z => kernel p z * h (y+z)) :=
    ((kernel_integrable hp).mul_const B).mono' (by fun_prop)
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < kernel p z from exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hb _).1 (exp_pos _).le)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y z => kernel p z * h (y+z)) (F' := fun y z => kernel p z * deriv h (y+z))
    (s := Set.univ) (bound := fun z => kernel p z * B) univ_mem
    (Eventually.of_forall fun y => (hi y).aestronglyMeasurable) (hi t) ?_ ?_
    ((kernel_integrable hp).mul_const B) ?_).2
  · exact (show Continuous (fun z => kernel p z * deriv h (t+z)) by fun_prop).aestronglyMeasurable
  · filter_upwards with z
    intro y _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < kernel p z from exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hb _).2 (exp_pos _).le
  · filter_upwards with z
    intro y _
    simpa only [mul_one, Function.comp_apply] using! (((hc.differentiable one_ne_zero (y+z)).hasDerivAt.comp y
      ((hasDerivAt_id' y).add_const z)).const_mul (kernel p z))

lemma term_integrable (hp : 0 < p) (hc : ContDiff ℝ 1 h) {B : ℝ}
    (hb : ∀ t, |h t| ≤ B ∧ |deriv h t| ≤ B) (t : ℝ) :
    Integrable (term p h t) := by
  have hk : Continuous (kernel p) := by unfold kernel; fun_prop
  have hd := hc.continuous_deriv le_rfl
  have hi : Integrable (fun d => kernel p (d-t)) := by
    simpa only [sub_eq_add_neg] using (kernel_integrable hp).comp_add_right (-t)
  refine (hi.mul_const B).mono' (show Continuous (term p h t) by unfold term; fun_prop).aestronglyMeasurable ?_
  filter_upwards with d
  rw [term, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (show 0 < kernel p (d-t) from exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hb _).2 (exp_pos _).le

lemma symm_integral (hp : 0 < p) (hc : ContDiff ℝ 1 h) {B : ℝ}
    (hb : ∀ t, |h t| ≤ B ∧ |deriv h t| ≤ B) (t : ℝ) :
    (∫ d, symmTerm p h t d) = 2 * -deriv (conv p h) t := by
  have hi := term_integrable hp hc hb t
  have he : (∫ d, term p h t d) = -deriv (conv p h) t := by
    rw [(conv_deriv hp hc hb t).deriv, ← integral_neg, ← integral_add_left_eq_self (term p h t) t]
    simp only [term, add_sub_cancel_left, mul_neg]
  unfold symmTerm
  rw [integral_add hi hi.comp_neg, integral_neg_eq_self, he, two_mul]

lemma symm_formula (hc : ContDiff ℝ 1 h) (he : Function.Even h) (p t d : ℝ) :
    symmTerm p h t d = -deriv h d * (kernel p (d-t) - kernel p (d+t)) := by
  have hd := (hc.differentiable one_ne_zero (-d)).hasDerivAt.comp d (hasDerivAt_id' d).neg
  have heq : h ∘ (fun x : ℝ => -x) = h := funext he
  change HasDerivAt (h ∘ fun x => -x) (deriv h (-d) * (-1)) d at hd
  rw [heq] at hd
  have hr : deriv h (-d) = -deriv h d := by linarith [hd.deriv]
  unfold symmTerm term
  rw [hr, show -d-t = -(d+t) by ring, kernel_even p (d+t)]
  ring

lemma conv_slope (hp : 0 < p) (hc : ContDiff ℝ 1 h) {B : ℝ}
    (hb : ∀ t, |h t| ≤ B ∧ |deriv h t| ≤ B) (he : Function.Even h) (hm : AntitoneOn h (Ici 0))
    {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    -deriv (conv p h) u / u ≤ -deriv (conv p h) 1 * exp ((1-u^2)*p/2) := by
  let C := u*exp ((1-u^2)*p/2)
  have hs (d : ℝ) (hd : 0 ≤ d) : symmTerm p h u d ≤ symmTerm p h 1 d * C := by
    rcases hd.eq_or_lt with rfl|hd
    · simp [symm_formula hc he, kernel]
    have hneg : 0 ≤ -deriv h d := by
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hd)]
      exact neg_nonneg.mpr hm.derivWithin_nonpos
    rw [symm_formula hc he, symm_formula hc he, mul_assoc]
    exact mul_le_mul_of_nonneg_left (kernel_comparison hp hu hu' hd.le) hneg
  have hi (t : ℝ) : Integrable (symmTerm p h t) :=
    (term_integrable hp hc hb t).add (term_integrable hp hc hb t).comp_neg
  have ht : (∫ d, symmTerm p h u d) ≤ ∫ d, symmTerm p h 1 d * C := by
    apply integral_mono (hi u) ((hi 1).mul_const C)
    intro d
    rcases le_total 0 d with hd|hd
    · exact hs d hd
    · simpa only [symmTerm, neg_neg, add_comm] using hs (-d) (neg_nonneg.mpr hd)
  rw [integral_mul_const, symm_integral hp hc hb, symm_integral hp hc hb] at ht
  rw [div_le_iff₀ hu]
  unfold C at ht
  linarith only [ht]

/-- Recover the endpoint precision by an ordinary right limit. -/
lemma slope_of_split {g : ℝ → ℝ} {q : ℝ} (hq : 0 < q)
    (hsplit : ∀ p : ℝ, q < p → ∃ (h : ℝ → ℝ) (c : ℝ), 0 < c ∧ Function.Even h ∧
      AntitoneOn h (Ici 0) ∧ ContDiff ℝ 1 h ∧
      (∃ B : ℝ, ∀ t, |h t| ≤ B ∧ |deriv h t| ≤ B) ∧ ∀ t, g t = c * conv p h t)
    {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    -deriv g u / u ≤ -deriv g 1 * exp ((1-u^2)*q/2) := by
  have hc : Continuous (fun z : ℝ => -deriv g 1 * exp ((1-u^2)*z/2)) := by fun_prop
  apply ge_of_tendsto (hc.continuousWithinAt (x := q) (s := Ioi q)).tendsto
  filter_upwards [self_mem_nhdsWithin] with p hp
  obtain ⟨h, c, hc', he, hm, hd, ⟨B,hb⟩, heq⟩ := hsplit p hp
  have hpos : 0 < p := hq.trans hp
  have hder (t : ℝ) : deriv g t = c * deriv (conv p h) t := by
    rw [funext heq, deriv_const_mul _ (conv_deriv hpos hd hb t).differentiableAt]
  rw [hder, hder, ← mul_neg, ← mul_neg, mul_div_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (conv_slope hpos hd hb he hm hu hu') hc'.le

end CubeSections.Convolution

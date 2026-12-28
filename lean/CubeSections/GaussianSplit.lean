-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
public import CubeSections.Unimodal
@[expose] public section
noncomputable section
namespace CubeSections.GaussianSplit

open MeasureTheory Set Real Endpoint
open scoped RealInnerProductSpace ContDiff

variable {N k : ℕ}

/-- Position along a column, in units of its length. -/
def coord (v : E k) : E k →ₗ[ℝ] ℝ where
  toFun y := ⟪v, y⟫ / ‖v‖^2
  map_add' x y := by rw [inner_add_right, add_div]
  map_smul' a x := by simp [real_inner_smul_right, mul_div_assoc]

/-- Multiply the component along v by L, leaving its orthogonal complement fixed. -/
def stretch (v : E k) (L : ℝ) : E k →ₗ[ℝ] E k :=
  LinearMap.id + (L-1) • (coord v).smulRight v

lemma coord_self {v : E k} (hv : 0 < ‖v‖^2) : coord v v = 1 := by
  change ⟪v, v⟫ / ‖v‖^2 = 1
  rw [real_inner_self_eq_norm_sq, div_self hv.ne']

lemma norm_stretch_line {v : E k} (hv : 0 < ‖v‖^2) (y : E k) (L z : ℝ) :
    ‖stretch v L (z • v + y)‖^2 =
      ‖y‖^2 + ‖v‖^2 * (L^2 * (z + coord v y)^2 - (coord v y)^2) := by
  have hi : ⟪v, y⟫ = coord v y * ‖v‖^2 :=
    (div_mul_cancel₀ _ hv.ne').symm
  have he : stretch v L (z • v + y) =
      (z + (L-1)*(z + coord v y)) • v + y := by
    change z • v + y + (L-1) • (coord v (z • v + y) • v) = _
    rw [map_add, map_smul, coord_self hv, smul_eq_mul, mul_one, smul_smul, add_smul]
    exact add_right_comm _ _ _
  rw [he, norm_add_sq_real, real_inner_smul_left, hi, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  ring

/-- Complete the square after removing variance 1/p from a line of precision q. -/
lemma complete_square {q p : ℝ} (hq : 0 < q) (hp : q < p) (u z : ℝ) :
    -p*z^2/2 - q/2 * ((p/(p-q))*(z+u)^2-u^2) =
      -(p^2/(2*(p-q))) * (z + q/p*u)^2 := by
  have hp' := hq.trans hp
  have hd := sub_pos.mpr hp
  field_simp
  ring

lemma split_exponent {s p : ℝ} (hs : 0 < s) {v : E k}
    (hq : 0 < ‖v‖^2/s) (hp : ‖v‖^2/s < p) (y : E k) (z : ℝ) :
    let q := ‖v‖^2/s;
    -p*z^2/2 + -‖stretch v (√(p/(p-q))) (z • v + y)‖^2/(2*s) =
      -‖y‖^2/(2*s) + -(p^2/(2*(p-q))) * (z + q/p*coord v y)^2 := by
  have hv : 0 < ‖v‖^2 := (div_pos_iff_of_pos_right hs).mp hq
  have hd := sub_pos.mpr hp
  have hp' := hq.trans hp
  dsimp only
  rw [norm_stretch_line hv, Real.sq_sqrt (by positivity),
    ← complete_square hq hp]
  ring

lemma split_line {s p : ℝ} (hs : 0 < s) {v : E k}
    (hq : 0 < ‖v‖^2/s) (hp : ‖v‖^2/s < p) (y : E k) :
    let q := ‖v‖^2/s
    (∫ z : ℝ, exp (-p*z^2/2) * exp (-‖stretch v (√(p/(p-q))) (z • v + y)‖^2/(2*s))) =
      exp (-‖y‖^2/(2*s)) * √(π / (p^2/(2*(p-q)))) := by
  dsimp only
  let q := ‖v‖^2/s
  let b := p^2/(2*(p-q))
  let a := q/p*coord v y
  rw [← integral_gaussian, ← integral_add_right_eq_self (fun z : ℝ => exp (-b*z^2)) a,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [← Real.exp_add, ← Real.exp_add, split_exponent hs hq hp]

/-- Every derivative of a finite Gaussian mixture is bounded globally. -/
theorem mixture_bounded {g : ℝ → ℝ} {r : ℝ} (hg : IsMixture g r) (n : ℕ) :
    ∃ C : ℝ, ∀ t, |iteratedDeriv n g t| ≤ C := by
  obtain ⟨ν, rfl⟩ := hg
  rw [mixture_iter]
  refine ⟨|√r ^ n| * (shiftConst n * 2) * (ν : Measure ℝ).real univ, fun t => ?_⟩
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ (component_bound _ _ t))

/-- The unnormalized cube integral associated with a column. -/
def peak (A : E N →ₗ[ℝ] E k) (s : ℝ) (i : Fin N) (t : ℝ) : ℝ :=
  ∫ x in cube N, weight A s (put i x t)

lemma peak_eq (A : E N →ₗ[ℝ] E k) (s : ℝ) (i : Fin N) :
    peak A s i = fun t => mass A s * profile A s i t := by
  funext t
  rw [profile, mul_div_cancel₀ _ (mass_positive A s).ne']
  rfl

lemma peak_bounded (A : E N →ₗ[ℝ] E k) {s : ℝ} (hs : 0 < s) (i : Fin N) :
    ∃ C : ℝ, ∀ t, |peak A s i t| ≤ C ∧ |deriv (peak A s i) t| ≤ C := by
  have hm := profile_isMixture A s i hs
  obtain ⟨C, hC⟩ := mixture_bounded hm 0
  obtain ⟨D, hD⟩ := mixture_bounded hm 1
  rw [iteratedDeriv_zero] at hC
  rw [iteratedDeriv_one] at hD
  rw [peak_eq]
  refine ⟨|mass A s| * max C D, fun t => ?_⟩
  rw [deriv_const_mul _ (hm.smooth.differentiable (by simp) t), abs_mul, abs_mul]
  exact ⟨mul_le_mul_of_nonneg_left ((hC t).trans (le_max_left _ _)) (abs_nonneg _),
    mul_le_mul_of_nonneg_left ((hD t).trans (le_max_right _ _)) (abs_nonneg _)⟩

lemma swap (A : E N →ₗ[ℝ] E k) {s p : ℝ} (hs : 0 < s) (hp : 0 < p)
    (i : Fin N) (t : ℝ) :
    (∫ z : ℝ, exp (-p*z^2/2) * peak A s i (t+z)) =
      ∫ x in cube N, ∫ z : ℝ, exp (-p*z^2/2) * weight A s (put i x (t+z)) := by
  let : IsFiniteMeasure ((volume : Measure (E N)).restrict (cube N)) :=
    isFiniteMeasure_restrict.mpr cube_compact.measure_lt_top.ne
  have hg : Integrable (fun z : ℝ => exp (-p*z^2/2)) := by
    convert integrable_exp_neg_mul_sq (show 0 < p/2 by positivity) using 1
    funext z
    congr 1
    ring
  have hw : Continuous (fun u : ℝ × E N => weight A s (put i u.2 (t + u.1))) :=
    (weight_cont A s).comp ((put_cont i).comp
      (by fun_prop : Continuous (fun u : ℝ × E N => (t + u.1, u.2))))
  unfold peak
  simp_rw [← integral_const_mul]
  apply integral_integral_swap
  refine (hg.comp_fst (volume.restrict (cube N))).mono' ?_ ?_
  · exact ((by fun_prop : Continuous (fun u : ℝ × E N => exp (-p*u.1^2/2))).mul hw).aestronglyMeasurable
  · filter_upwards with u
    simp only [Function.uncurry, weight, Real.norm_eq_abs, abs_of_pos
      (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

/-- The stretch adds precisely the quadratic penalty with coefficient
r = q²/(p-q) in the coordinate along the chosen column. -/
theorem peak_stretch_eq (A : E N →ₗ[ℝ] E k) {s : ℝ} (hs : 0 < s) (i : Fin N)
    (hq : 0 < ‖col A i‖^2/s) {p : ℝ} (hp : ‖col A i‖^2/s < p) (d : ℝ) :
    let v := col A i
    let q := ‖v‖^2/s
    let r := q^2/(p-q)
    peak ((stretch v (√(p/(p-q)))).comp A) s i d =
      ∫ x in cube N, exp (-‖A (put i x d)‖^2/(2*s) -
        r/2 * (d + coord v (A (put i x 0)))^2) := by
  intro v q r
  have hv : 0 < ‖v‖^2 := (div_pos_iff_of_pos_right hs).mp hq
  have hd : 0 < p-q := sub_pos.mpr hp
  have hp' := hq.trans hp
  have hr : r = q * (p/(p-q) - 1) := by
    unfold r
    field_simp
    ring
  unfold peak
  apply integral_congr_ae
  filter_upwards with x
  have hc : coord v (A (put i x d)) = d + coord v (A (put i x 0)) := by
    rw [put_decomp i x d, map_add A, map_smul A, map_add, map_smul]
    change d • coord v v + _ = _
    rw [coord_self hv, smul_eq_mul, mul_one]
  have hn := norm_stretch_line hv (A (put i x d)) (√(p/(p-q))) 0
  rw [zero_smul, zero_add, zero_add, hc, Real.sq_sqrt (by positivity)] at hn
  rw [weight, LinearMap.comp_apply, hn, hr]
  congr 1
  unfold q
  ring

/-- Convolving the stretched cube integral restores the original one,
up to the integral of the Gaussian obtained by completing the square. -/
theorem convolve_peak (A : E N →ₗ[ℝ] E k) {s : ℝ} (hs : 0 < s) (i : Fin N)
    (hq : 0 < ‖col A i‖^2/s) {p : ℝ} (hp : ‖col A i‖^2/s < p) (t : ℝ) :
    let q := ‖col A i‖^2/s
    let B := (stretch (col A i) (√(p/(p-q)))).comp A
    (∫ z : ℝ, exp (-p*z^2/2) * peak B s i (t+z)) =
      peak A s i t * √(π / (p^2/(2*(p-q)))) := by
  dsimp only
  rw [swap _ hs (hq.trans hp), peak, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  have hput (z : ℝ) : A (put i x (t+z)) = z • col A i + A (put i x t) := by
    rw [put_decomp i x (t+z), put_decomp i x t, add_comm t z, add_smul, add_assoc,
      map_add, map_smul]
    rfl
  simp only [weight, LinearMap.comp_apply, hput]
  exact split_line hs hq hp (A (put i x t))

/-- Gaussian variance split for the slope comparison in §2.
The residual profile is an unnormalized cube integral with the component
parallel to the chosen column stretched by the factor √(p/(p-q)). -/
theorem split (A : E N →ₗ[ℝ] E k) {s : ℝ} (hs : 0 < s) (i : Fin N)
    (hq : 0 < ‖col A i‖^2/s) {p : ℝ} (hp : ‖col A i‖^2/s < p) :
    ∃ (h : ℝ → ℝ) (c : ℝ), 0 < c ∧ Function.Even h ∧ AntitoneOn h (Ici 0) ∧
      ContDiff ℝ 1 h ∧ (∃ B : ℝ, ∀ t, |h t| ≤ B ∧ |deriv h t| ≤ B) ∧
      ∀ t, profile A s i t = c * ∫ z : ℝ, exp (-p*z^2/2) * h (t+z) := by
  let q := ‖col A i‖^2/s
  let B := (stretch (col A i) (√(p/(p-q)))).comp A
  let K := √(π / (p^2/(2*(p-q))))
  have hK : 0 < K := by
    have hd : 0 < p-q := sub_pos.mpr hp
    have hp' := hq.trans hp
    unfold K
    positivity
  have hm := mass_positive A s
  refine ⟨peak B s i, (mass A s * K)⁻¹, inv_pos.mpr (mul_pos hm hK),
    ?_, ?_, ?_, peak_bounded B hs i, ?_⟩
  · rw [peak_eq]
    intro t
    exact congrArg (mass B s * ·) (profile_even B s i t)
  · rw [peak_eq]
    intro u hu t ht hut
    exact mul_le_mul_of_nonneg_left (profile_antitone B hs i hu ht hut) (mass_positive B s).le
  · rw [peak_eq]
    exact contDiff_const.mul ((profile_smooth B s i hs).of_le (by simp))
  · intro t
    have he : (∫ z : ℝ, exp (-p*z^2/2) * peak B s i (t+z)) = peak A s i t * K :=
      convolve_peak A hs i hq hp t
    rw [he, peak_eq A]
    field_simp

end CubeSections.GaussianSplit

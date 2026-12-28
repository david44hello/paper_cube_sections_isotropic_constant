-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeSections.Analysis

@[expose] public section

noncomputable section

namespace CubeSections.Inertia

open MeasureTheory
open scoped BigOperators

/-! §5, two evaluations of the divergence. The one-dimensional means use
Lebesgue measure divided by two. All the section expectations below are
Bochner integrals of real-valued functions. -/

def w (t : ℝ) : ℝ := 1 - t ^ 2
def h (t : ℝ) : ℝ := t * w t
def v (t : ℝ) : ℝ := w t
def dh (t : ℝ) : ℝ := w t * (1 - 5 * t ^ 2)
def dv (t : ℝ) : ℝ := -4 * t * w t

/-- Scalar tests in the two applications of uniform replacement. -/
def oddTest (t : ℝ) : ℝ := dh t - 2 * t * h t
def evenTest (t : ℝ) : ℝ := (v t - 4 / 5) * (3 * w t - 2)

theorem w_deriv (t : ℝ) : HasDerivAt w (-2 * t) t := by
  convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).pow 2) using 1
  <;> first | rfl | ring

theorem wh_deriv (t : ℝ) : HasDerivAt (fun s => w s * h s) (dh t) t := by
  convert (w_deriv t).mul ((hasDerivAt_id' t).mul (w_deriv t)) using 1
  <;> first | rfl | (simp only [dh, w, Pi.mul_apply]; ring)

theorem wv_deriv (t : ℝ) : HasDerivAt (fun s => w s * v s) (dv t) t := by
  convert (w_deriv t).mul (w_deriv t) using 1
  <;> first | rfl | (unfold dv; ring)

theorem odd_primitive (t : ℝ) :
    HasDerivAt (fun s => w s ^ 2 * h s) (w t * oddTest t) t := by
  have H := (w_deriv t).mul (wh_deriv t)
  convert H using 1
  · funext s
    simp only [Pi.mul_apply, sq, mul_assoc]
  · unfold oddTest
    ring

theorem h_odd (t : ℝ) : h (-t) = -h t := by simp [h, w]
theorem v_even (t : ℝ) : v (-t) = v t := by simp [v, w]

theorem w_nonneg {t : ℝ} (ht : |t| ≤ 1) : 0 ≤ w t := by
  unfold w
  nlinarith [sq_abs t, abs_nonneg t]

theorem w_le_one (t : ℝ) : w t ≤ 1 := sub_le_self _ (sq_nonneg _)

theorem abs_h_le {t : ℝ} (ht : |t| ≤ 1) : |h t| ≤ 1 := by
  rw [h, abs_mul, abs_of_nonneg (w_nonneg ht)]
  exact (mul_le_of_le_one_left (w_nonneg ht) ht).trans (w_le_one t)

theorem abs_v_le {t : ℝ} (ht : |t| ≤ 1) : |v t| ≤ 1 := by
  rw [v, abs_of_nonneg (w_nonneg ht)]
  exact w_le_one t

theorem abs_dh_le {t : ℝ} (ht : |t| ≤ 1) : |dh t| ≤ 1 := by
  rw [dh, abs_le]
  constructor
  · unfold w
    nlinarith [sq_nonneg (5 * t ^ 2 - 3)]
  · exact (mul_le_of_le_one_right (w_nonneg ht) (by nlinarith [sq_nonneg t])).trans
      (w_le_one t)

theorem abs_dv_le {t : ℝ} (ht : |t| ≤ 1) : |dv t| ≤ 2 := by
  rw [dv, abs_mul, abs_mul, abs_of_nonneg (w_nonneg ht)]
  norm_num
  unfold w
  nlinarith [sq_nonneg (2 * |t| - 1), mul_nonneg (abs_nonneg t) (sq_nonneg (2 * |t| - 1)),
    sq_abs t, congrArg (fun a : ℝ => |t| * a) (sq_abs t)]

theorem abs_oddTest_le {t : ℝ} (ht : |t| ≤ 1) : |oddTest t| ≤ 9 / 7 := by
  have hw := w_nonneg ht
  unfold oddTest dh h w at *
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (7 * t ^ 2 - 4), mul_nonneg hw (sq_nonneg t)]

theorem abs_evenTest_le {t : ℝ} (ht : |t| ≤ 1) : |evenTest t| ≤ 8 / 5 := by
  have hw := w_nonneg ht
  have hu := w_le_one t
  rw [evenTest, v, abs_le]
  constructor <;> nlinarith [sq_nonneg (15 * w t - 11)]

def mean (f : ℝ → ℝ) : ℝ := (∫ t in (-1 : ℝ)..1, f t) / 2

/-- Integration rule for the even polynomials of degree at most six. -/
theorem mean_poly (a b c d : ℝ) :
    mean (fun t => a + b * t ^ 2 + c * t ^ 4 + d * t ^ 6) =
      a + b / 3 + c / 5 + d / 7 := by
  unfold mean
  repeat rw [intervalIntegral.integral_add (by exact Continuous.intervalIntegrable (by fun_prop) _ _) (by exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul, integral_pow]
  norm_num
  ring

theorem mean_w : mean w = 2 / 3 := by
  convert mean_poly 1 (-1) 0 0 using 1
  · congr 1
    funext t
    unfold w
    ring
  · norm_num

theorem mean_w_sq : mean (fun t => w t ^ 2) = 8 / 15 := by
  convert mean_poly 1 (-2) 1 0 using 1
  · congr 1
    funext t
    unfold w
    ring
  · norm_num

theorem mean_w_cube : mean (fun t => w t ^ 3) = 16 / 35 := by
  convert mean_poly 1 (-3) 3 (-1) using 1
  · congr 1
    funext t
    unfold w
    ring
  · norm_num

theorem mean_wv : mean (fun t => w t * v t) = (4 / 5) * mean w := by
  simp only [v, ← pow_two, mean_w_sq, mean_w]
  norm_num

theorem mean_oddTest : mean (fun t => w t * oddTest t) = 0 := by
  unfold mean
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => odd_primitive t)
    (Continuous.intervalIntegrable (by unfold w oddTest dh h w; fun_prop) _ _)]
  norm_num [w, h]

theorem mean_evenTest : mean (fun t => w t * evenTest t) = 16 / 175 := by
  convert mean_poly (1/5) (-9/5) (23/5) (-3) using 1
  · congr 1
    funext t
    unfold evenTest v w
    ring
  · norm_num

section Sums

variable {ι : Type*} [Fintype ι]

def traceWL (x l : ι → ℝ) : ℝ := ∑ i, w (x i) * l i
def diagonal (x l : ι → ℝ) : ℝ := ∑ i, w (x i) * l i * (1 - 3 * x i ^ 2)
def mixed (x y : ι → ℝ) : ℝ := ∑ i, x i * w (x i) * y i
def oddField (x l : ι → ℝ) : ℝ := ∑ i, l i * dh (x i)
def evenField (x y : ι → ℝ) : ℝ := ∑ i, y i * dv (x i)
def delta (ρ : ι → ℝ) : ℝ := ∑ i, ρ i ^ 2

/-- Uniform replacement's deterministic term, with the same test on every coordinate. -/
def leading (ρ : ι → ℝ) (b : ℝ → ℝ) : ℝ :=
  9 / 4 * ∑ i, ρ i ^ 2 * mean (fun t => w t * b t)

theorem leading_odd (ρ : ι → ℝ) : leading ρ oddTest = 0 := by
  simp [leading, mean_oddTest]

theorem leading_even (ρ : ι → ℝ) :
    leading ρ evenTest = (9 / 4) * (16 / 175) * delta ρ := by
  simp only [leading, mean_evenTest, ← Finset.sum_mul, delta]
  ring

theorem diagonal_eq (x l : ι → ℝ) :
    diagonal x l = 2 / 5 * traceWL x l + 3 / 5 * oddField x l := by
  unfold diagonal traceWL oddField
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold dh
  ring

theorem evenField_eq (x y : ι → ℝ) : evenField x y = -4 * mixed x y := by
  unfold evenField mixed
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold dv
  ring

/-- Finite-sum form of the pairing when SᵀS = WPW and y = PWLx. -/
theorem mixed_eq_pairing {κ : Type*} [Fintype κ] (x l y : ι → ℝ)
    (S : κ → ι → ℝ) (P : ι → ι → ℝ)
    (hS : ∀ i j, ∑ a, S a i * S a j = w (x i) * P i j * w (x j))
    (hy : ∀ i, y i = ∑ j, P i j * w (x j) * l j * x j) :
    mixed x y = ∑ a, (∑ i, S a i * x i) * (∑ j, S a j * (l j * x j)) := by
  unfold mixed
  simp only [hy, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun a i => ∑ j, S a i * x i * (S a j * (l j * x j)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm (s := (Finset.univ : Finset κ))]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = (∑ a, S a i * S a j) * (x i * l j * x j) := by rw [hS]; ring
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X L Y : Ω → ι → ℝ} {ρ : ι → ℝ} {D k A B : ℝ}

theorem diagonal_integral [IsProbabilityMeasure μ]
    (htr : ∀ᵐ z ∂μ, traceWL (X z) (L z) = k)
    (hi : Integrable (fun z => oddField (X z) (L z)) μ) :
    (∫ z, diagonal (X z) (L z) ∂μ) =
      2 / 5 * k + 3 / 5 * ∫ z, oddField (X z) (L z) ∂μ := by
  calc
    _ = ∫ z, 2 / 5 * k + 3 / 5 * oddField (X z) (L z) ∂μ := by
      apply integral_congr_ae
      filter_upwards [htr] with z hz
      rw [diagonal_eq, hz]
    _ = _ := by
      rw [integral_add (integrable_const _) (hi.const_mul _), integral_const, integral_const_mul]
      simp

theorem mixed_integral :
    (∫ z, evenField (X z) (Y z) ∂μ) = -4 * ∫ z, mixed (X z) (Y z) ∂μ := by
  simp only [evenField_eq, integral_const_mul]

theorem diagonal_error [IsProbabilityMeasure μ]
    (htr : ∀ᵐ z ∂μ, traceWL (X z) (L z) = k)
    (hi : Integrable (fun z => oddField (X z) (L z)) μ)
    (ho : |∫ z, oddField (X z) (L z) ∂μ| ≤ A) :
    |(∫ z, diagonal (X z) (L z) ∂μ) - 2 / 5 * k| ≤ 3 / 5 * A := by
  rw [diagonal_integral htr hi, add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3/5)]
  exact mul_le_mul_of_nonneg_left ho (by norm_num)

theorem mixed_error
    (he : |(∫ z, evenField (X z) (Y z) ∂μ) + leading ρ evenTest| ≤ B) :
    |4 * (∫ z, mixed (X z) (Y z) ∂μ) - 9 / 4 * (16 / 175) * delta ρ| ≤ B := by
  rw [mixed_integral, leading_even, neg_mul, neg_add_eq_sub, abs_sub_comm] at he
  exact he

/-- Exact signed residual. The odd and even errors enter with opposite signs. -/
theorem inertia_residual [IsProbabilityMeasure μ] (ρ : ι → ℝ)
    (htr : ∀ᵐ z ∂μ, traceWL (X z) (L z) = k)
    (hi : Integrable (fun z => oddField (X z) (L z)) μ)
    (hmain : D = (∫ z, diagonal (X z) (L z) ∂μ) + 2 * ∫ z, mixed (X z) (Y z) ∂μ) :
    D - (2 / 5 * k + 18 / 175 * delta ρ) =
      3 / 5 * (∫ z, oddField (X z) (L z) ∂μ) -
      1 / 2 * ((∫ z, evenField (X z) (Y z) ∂μ) + leading ρ evenTest) := by
  rw [hmain, diagonal_integral htr hi, mixed_integral, leading_even]
  ring

/-- Reduction from (oddfield), (evenfield) for the two polynomial tests. -/
theorem inertia_of_fields [IsProbabilityMeasure μ]
    (htr : ∀ᵐ z ∂μ, traceWL (X z) (L z) = k)
    (hi : Integrable (fun z => oddField (X z) (L z)) μ)
    (hmain : D = (∫ z, diagonal (X z) (L z) ∂μ) + 2 * ∫ z, mixed (X z) (Y z) ∂μ)
    (ho : |∫ z, oddField (X z) (L z) ∂μ| ≤ A)
    (he : |(∫ z, evenField (X z) (Y z) ∂μ) + leading ρ evenTest| ≤ B) :
    |D - (2 / 5 * k + 18 / 175 * delta ρ)| ≤ 3 / 5 * A + 1 / 2 * B := by
  rw [inertia_residual ρ htr hi hmain]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3/5),
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact add_le_add (mul_le_mul_of_nonneg_left ho (by norm_num))
    (mul_le_mul_of_nonneg_left he (by norm_num))

end Sums

section Estimates

variable {ι : Type*} [Fintype ι]

def weightedSq (x a : ι → ℝ) : ℝ := ∑ i, w (x i) * a i ^ 2
def coupling (x l y : ι → ℝ) : ℝ := ∑ i, w (x i) * l i * |y i|
def weightedTest (b : ℝ → ℝ) (x l : ι → ℝ) : ℝ := ∑ i, w (x i) * l i ^ 2 * b (x i)
def oddCross (x l y : ι → ℝ) : ℝ := ∑ i, y i * w (x i) * l i * h (x i)
def evenCross (x l y : ι → ℝ) : ℝ := ∑ i, w (x i) * l i * y i * dv (x i)
def evenSquare (x y : ι → ℝ) : ℝ := ∑ i, w (x i) * v (x i) * y i ^ 2

/-- The diagonal of Λ is denoted by d. -/
def lambdaBlock (x l y d : ι → ℝ) : ℝ :=
  ∑ i, d i * (2 * x i * y i + (3 * w (x i) - 2) * l i)

def diagDefect (x l d : ι → ℝ) : ℝ :=
  ∑ i, l i * |d i - (v (x i) - 4 / 5) * w (x i) * l i|

/-- Use Y = R and q = h for the odd field, Y = Λᵀ and q = id for the even field. -/
def cubic (x : ι → ℝ) (q : ℝ → ℝ) (P Y : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * q (x j) * Real.sqrt (w (x i) * w (x j)) * P i j ^ 2 * Y i j

variable {x l y d : ι → ℝ}

theorem coupling_nonneg (hx : ∀ i, |x i| ≤ 1) (hl : ∀ i, 0 ≤ l i) (y : ι → ℝ) :
    0 ≤ coupling x l y :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (w_nonneg (hx i)) (hl i)) (abs_nonneg _)

theorem coupling_young (hx : ∀ i, |x i| ≤ 1) (l y : ι → ℝ) (r : ℝ) :
    2 * r * coupling x l y ≤ r ^ 2 * weightedSq x l + weightedSq x y := by
  unfold coupling weightedSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hs := mul_nonneg (w_nonneg (hx i)) (sq_nonneg (r * l i - |y i|))
  rw [sub_sq, sq_abs] at hs
  linarith only [hs]

theorem oddCross_le (hx : ∀ i, |x i| ≤ 1) (hl : ∀ i, 0 ≤ l i) (y : ι → ℝ) :
    |oddCross x l y| ≤ coupling x l y := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _) (abs_h_le (hx i))).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (hl i), abs_of_nonneg (w_nonneg (hx i))]
  exact le_of_eq (by ring)

theorem evenCross_le (hx : ∀ i, |x i| ≤ 1) (hl : ∀ i, 0 ≤ l i) (y : ι → ℝ) :
    |evenCross x l y| ≤ 2 * coupling x l y := by
  unfold coupling
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul, mul_comm]
  apply (mul_le_mul_of_nonneg_right (abs_dv_le (hx i)) (abs_nonneg _)).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (hl i), abs_of_nonneg (w_nonneg (hx i))]

theorem evenSquare_le (hx : ∀ i, |x i| ≤ 1) (y : ι → ℝ) :
    |evenSquare x y| ≤ weightedSq x y := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (y i)), abs_of_nonneg (w_nonneg (hx i))]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (w_nonneg (hx i)) (abs_v_le (hx i))) (sq_nonneg _)

theorem abs_three_w_sub_two {t : ℝ} (ht : |t| ≤ 1) : |3 * w t - 2| ≤ 2 := by
  rw [abs_le]
  constructor <;> linarith [w_nonneg ht, w_le_one t]

theorem lambdaBlock_le (hx : ∀ i, |x i| ≤ 1) (hl : ∀ i, 0 ≤ l i)
    (hd : ∀ i, |d i| ≤ 2 * w (x i) * l i) (y : ι → ℝ) :
    |lambdaBlock x l y d - weightedTest evenTest x l| ≤
      4 * coupling x l y + 2 * diagDefect x l d := by
  unfold lambdaBlock weightedTest coupling diagDefect
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [show d i * (2 * x i * y i + (3 * w (x i) - 2) * l i) -
      w (x i) * l i ^ 2 * evenTest (x i) =
      d i * (2 * x i * y i) + (3 * w (x i) - 2) * l i *
        (d i - (v (x i) - 4/5) * w (x i) * l i) by unfold evenTest; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hw := w_nonneg (hx i)
    calc
      _ ≤ (2 * w (x i) * l i) * (2 * 1 * |y i|) := by
        gcongr
        · exact mul_nonneg (mul_nonneg (by norm_num) hw) (hl i)
        · exact hd i
        · exact hx i
      _ = _ := by ring
  · rw [abs_mul, abs_mul, abs_of_nonneg (hl i), ← mul_assoc 2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (abs_three_w_sub_two (hx i)) (hl i)) (abs_nonneg _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X L Y Z : Ω → ι → ℝ}

theorem coupling_integrable
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| ≤ 1) (hl : ∀ᵐ z ∂μ, ∀ i, 0 ≤ L z i)
    (hj : AEStronglyMeasurable (fun z => coupling (X z) (L z) (Y z)) μ)
    (hM : Integrable (fun z => weightedSq (X z) (L z)) μ)
    (hY : Integrable (fun z => weightedSq (X z) (Y z)) μ) :
    Integrable (fun z => coupling (X z) (L z) (Y z)) μ := by
  refine (hM.add hY).mono' hj ?_
  filter_upwards [hx, hl] with z hxz hlz
  have hp := coupling_nonneg hxz hlz (Y z)
  rw [Real.norm_eq_abs, abs_of_nonneg hp, Pi.add_apply]
  linarith only [hp, coupling_young hxz (L z) (Y z) 1]

/-- Cauchy–Schwarz over the section and the coordinate sum simultaneously.
This also covers vanishing moments. -/
theorem coupling_integral_sq
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| ≤ 1)
    (hJ : Integrable (fun z => coupling (X z) (L z) (Y z)) μ)
    (hM : Integrable (fun z => weightedSq (X z) (L z)) μ)
    (hY : Integrable (fun z => weightedSq (X z) (Y z)) μ) :
    (∫ z, coupling (X z) (L z) (Y z) ∂μ) ^ 2 ≤
      (∫ z, weightedSq (X z) (L z) ∂μ) * ∫ z, weightedSq (X z) (Y z) ∂μ := by
  have H : ∀ r : ℝ, 0 ≤ (∫ z, weightedSq (X z) (L z) ∂μ) * (r * r) +
      (-2 * ∫ z, coupling (X z) (L z) (Y z) ∂μ) * r +
      ∫ z, weightedSq (X z) (Y z) ∂μ := by
    intro r
    have hr := integral_mono_ae (hJ.const_mul (2 * r)) ((hM.const_mul (r ^ 2)).add hY)
      (by
        filter_upwards [hx] with z hz
        exact coupling_young hz (L z) (Y z) r)
    simp only [Pi.add_apply] at hr
    rw [integral_add (hM.const_mul (r ^ 2)) hY, integral_const_mul, integral_const_mul] at hr
    linarith only [hr]
  have hd := discrim_le_zero H
  unfold discrim at hd
  linarith only [hd]

theorem delta_nonneg (ρ : ι → ℝ) : 0 ≤ delta ρ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem weightedSq_nonneg (hx : ∀ i, |x i| ≤ 1) (l : ι → ℝ) :
    0 ≤ weightedSq x l :=
  Finset.sum_nonneg fun i _ => mul_nonneg (w_nonneg (hx i)) (sq_nonneg _)

theorem coupling_bound {ρ : ι → ℝ} {m M T : ℝ} (hm : 0 ≤ m)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| ≤ 1)
    (hJ : Integrable (fun z => coupling (X z) (L z) (Y z)) μ)
    (hM : Integrable (fun z => weightedSq (X z) (L z)) μ)
    (hY : Integrable (fun z => weightedSq (X z) (Y z)) μ)
    (hM' : (∫ z, weightedSq (X z) (L z) ∂μ) ≤ M * delta ρ)
    (hY' : (∫ z, weightedSq (X z) (Y z) ∂μ) ≤ T * m * delta ρ) :
    (∫ z, coupling (X z) (L z) (Y z) ∂μ) ≤
      Real.sqrt (M * T) * (Real.sqrt m * delta ρ) := by
  have hm0 : 0 ≤ M * delta ρ := le_trans (integral_nonneg_of_ae
    (hx.mono fun z hz => weightedSq_nonneg hz (L z))) hM'
  have hy0 : 0 ≤ ∫ z, weightedSq (X z) (Y z) ∂μ := integral_nonneg_of_ae
    (hx.mono fun z hz => weightedSq_nonneg hz (Y z))
  have hsq := (coupling_integral_sq hx hJ hM hY).trans (mul_le_mul hM' hY' hy0 hm0)
  have hd := delta_nonneg ρ
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ M * delta ρ * (T * m * delta ρ) := hsq
    _ = M * T * (Real.sqrt m * delta ρ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm]
      ring
    _ ≤ _ := by
      rw [mul_pow (Real.sqrt (M * T))]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rcases le_total 0 (M * T) with hp | hp
      · exact (Real.sq_sqrt hp).ge
      · exact hp.trans (sq_nonneg _)

theorem abs_integral_bound {f g : Ω → ℝ} (hg : Integrable g μ)
    (hfg : ∀ᵐ z ∂μ, |f z| ≤ g z) :
    |∫ z, f z ∂μ| ≤ ∫ z, g z ∂μ := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le (f := f) hg
    (by simpa only [Real.norm_eq_abs] using hfg)

theorem lambdaBlock_error
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| ≤ 1) (hl : ∀ᵐ z ∂μ, ∀ i, 0 ≤ L z i)
    (hd : ∀ᵐ z ∂μ, ∀ i, |Z z i| ≤ 2 * w (X z i) * L z i)
    (hJ : Integrable (fun z => coupling (X z) (L z) (Y z)) μ)
    (hZ : Integrable (fun z => diagDefect (X z) (L z) (Z z)) μ)
    (hB : Integrable (fun z => lambdaBlock (X z) (L z) (Y z) (Z z)) μ)
    (hU : Integrable (fun z => weightedTest evenTest (X z) (L z)) μ) :
    |(∫ z, lambdaBlock (X z) (L z) (Y z) (Z z) ∂μ) -
      ∫ z, weightedTest evenTest (X z) (L z) ∂μ| ≤
      4 * (∫ z, coupling (X z) (L z) (Y z) ∂μ) +
      2 * ∫ z, diagDefect (X z) (L z) (Z z) ∂μ := by
  rw [← integral_sub hB hU, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hJ.const_mul 4) (hZ.const_mul 2)]
  apply abs_integral_bound ((hJ.const_mul 4).add (hZ.const_mul 2))
  filter_upwards [hx, hl, hd] with z hxz hlz hdz
  exact lambdaBlock_le hxz hlz hdz (Y z)

variable {P R Λ : Ω → ι → ι → ℝ} {ρ : ι → ℝ} {U J C F Q : ℝ}

/-- The odd divergence identity, with separate estimates for
uniform replacement, the mixed sum and the cubic sum. -/
theorem oddField_bound
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| ≤ 1) (hl : ∀ᵐ z ∂μ, ∀ i, 0 ≤ L z i)
    (hJ : Integrable (fun z => coupling (X z) (L z) (Y z)) μ)
    (hdiv : (∫ z, oddField (X z) (L z) ∂μ) =
      (∫ z, weightedTest oddTest (X z) (L z) ∂μ) +
      2 * (∫ z, oddCross (X z) (L z) (Y z) ∂μ) +
      2 * ∫ z, cubic (X z) h (P z) (R z) ∂μ)
    (hu : |(∫ z, weightedTest oddTest (X z) (L z) ∂μ) - leading ρ oddTest| ≤ U)
    (hj : (∫ z, coupling (X z) (L z) (Y z) ∂μ) ≤ J)
    (hc : (∫ z, |cubic (X z) h (P z) (R z)| ∂μ) ≤ C) :
    |∫ z, oddField (X z) (L z) ∂μ| ≤ U + 2 * J + 2 * C := by
  have hh : |∫ z, oddCross (X z) (L z) (Y z) ∂μ| ≤ J := by
    refine (abs_integral_bound hJ ?_).trans hj
    filter_upwards [hx, hl] with z hxz hlz
    exact oddCross_le hxz hlz (Y z)
  have hcc := abs_integral_le_integral_abs.trans hc
  rw [leading_odd, sub_zero] at hu
  rw [hdiv, abs_le]
  rw [abs_le] at hu hh hcc
  constructor <;> linarith only [hu, hh, hcc]

/-- The even divergence identity. The coefficient 6 for J
is 2 from the derivative and 4 from the diagonal of Λ. -/
theorem evenField_bound
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| ≤ 1) (hl : ∀ᵐ z ∂μ, ∀ i, 0 ≤ L z i)
    (hd : ∀ᵐ z ∂μ, ∀ i, |Z z i| ≤ 2 * w (X z i) * L z i)
    (hJ : Integrable (fun z => coupling (X z) (L z) (Y z)) μ)
    (hY : Integrable (fun z => weightedSq (X z) (Y z)) μ)
    (hZ : Integrable (fun z => diagDefect (X z) (L z) (Z z)) μ)
    (hB : Integrable (fun z => lambdaBlock (X z) (L z) (Y z) (Z z)) μ)
    (hU : Integrable (fun z => weightedTest evenTest (X z) (L z)) μ)
    (hdiv : (∫ z, evenField (X z) (Y z) ∂μ) =
      (∫ z, evenCross (X z) (L z) (Y z) ∂μ) +
      2 * (∫ z, evenSquare (X z) (Y z) ∂μ) -
      (∫ z, lambdaBlock (X z) (L z) (Y z) (Z z) ∂μ) -
      2 * ∫ z, cubic (X z) id (P z) (fun i j => Λ z j i) ∂μ)
    (hu : |(∫ z, weightedTest evenTest (X z) (L z) ∂μ) - leading ρ evenTest| ≤ U)
    (hj : (∫ z, coupling (X z) (L z) (Y z) ∂μ) ≤ J)
    (hq : (∫ z, weightedSq (X z) (Y z) ∂μ) ≤ Q)
    (hf : (∫ z, diagDefect (X z) (L z) (Z z) ∂μ) ≤ F)
    (hc : (∫ z, |cubic (X z) id (P z) (fun i j => Λ z j i)| ∂μ) ≤ C) :
    |(∫ z, evenField (X z) (Y z) ∂μ) + leading ρ evenTest| ≤
      U + 6 * J + 2 * Q + 2 * F + 2 * C := by
  have hh : |∫ z, evenCross (X z) (L z) (Y z) ∂μ| ≤ 2 * J := by
    have h1 := abs_integral_bound (f := fun z => evenCross (X z) (L z) (Y z))
      (hJ.const_mul 2) (by
        filter_upwards [hx, hl] with z hxz hlz
        exact evenCross_le hxz hlz (Y z))
    rw [integral_const_mul] at h1
    exact h1.trans (by linarith only [hj])
  have hq' : |∫ z, evenSquare (X z) (Y z) ∂μ| ≤ Q := by
    refine (abs_integral_bound hY ?_).trans hq
    filter_upwards [hx] with z hxz
    exact evenSquare_le hxz (Y z)
  have hb := lambdaBlock_error hx hl hd hJ hZ hB hU
  have hcc := abs_integral_le_integral_abs.trans hc
  rw [hdiv, abs_le]
  rw [abs_le] at hu hh hq' hb hcc
  constructor <;> linarith only [hu, hh, hq', hb, hcc, hj, hf]

/-! Integrability for the reductions. The moment hypotheses are needed for
the positive majorants. No integrability of the signed error terms is assumed. -/

theorem oddField_le (hx : ∀ i, |x i| ≤ 1) (hl : ∀ i, 0 ≤ l i) :
    |oddField x l| ≤ 4 * traceWL x l := by
  unfold traceWL
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  have hw := w_nonneg (hx i)
  have ht : |1 - 5 * x i ^ 2| ≤ 4 := by
    unfold w at hw
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (x i)]
  rw [dh, abs_mul, abs_mul, abs_of_nonneg (hl i), abs_of_nonneg hw]
  calc
    _ ≤ l i * (w (x i) * 4) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hw) (hl i)
    _ = _ := by ring

theorem oddField_integrable [IsFiniteMeasure μ] {k : ℝ}
    (mx : Measurable X) (ml : Measurable L)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| ≤ 1) (hl : ∀ᵐ z ∂μ, ∀ i, 0 ≤ L z i)
    (htr : ∀ᵐ z ∂μ, traceWL (X z) (L z) = k) :
    Integrable (fun z => oddField (X z) (L z)) μ := by
  refine (integrable_const (4 * k)).mono' (Measurable.aestronglyMeasurable ?_) ?_
  · unfold oddField dh w
    fun_prop
  · filter_upwards [hx, hl, htr] with z hxz hlz hz
    rw [Real.norm_eq_abs, ← hz]
    exact oddField_le hxz hlz

theorem weightedTest_le {b : ℝ → ℝ} {K : ℝ}
    (hb : ∀ t, |t| ≤ 1 → |b t| ≤ K) (hx : ∀ i, |x i| ≤ 1) (l : ι → ℝ) :
    |weightedTest b x l| ≤ K * weightedSq x l := by
  unfold weightedSq
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  have hw := mul_nonneg (w_nonneg (hx i)) (sq_nonneg (l i))
  rw [abs_mul, abs_of_nonneg hw, mul_comm]
  exact mul_le_mul_of_nonneg_right (hb _ (hx i)) hw

theorem weightedTest_integrable {b : ℝ → ℝ} {K : ℝ}
    (mb : Measurable b) (hb : ∀ t, |t| ≤ 1 → |b t| ≤ K)
    (mx : Measurable X) (ml : Measurable L)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| ≤ 1)
    (hM : Integrable (fun z => weightedSq (X z) (L z)) μ) :
    Integrable (fun z => weightedTest b (X z) (L z)) μ := by
  refine (hM.const_mul K).mono' (Measurable.aestronglyMeasurable ?_) ?_
  · unfold weightedTest w
    fun_prop
  · filter_upwards [hx] with z hxz
    rw [Real.norm_eq_abs]
    exact weightedTest_le hb hxz (L z)

theorem diagDefect_le (hx : ∀ i, |x i| ≤ 1) (hl : ∀ i, 0 ≤ l i)
    (hd : ∀ i, |d i| ≤ 2 * w (x i) * l i) :
    |diagDefect x l d| ≤ 3 * weightedSq x l := by
  unfold weightedSq
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  have hw := w_nonneg (hx i)
  have hv : |v (x i) - 4 / 5| ≤ 1 := by
    rw [abs_le, v]
    constructor <;> linarith [w_le_one (x i)]
  rw [abs_mul, abs_abs, abs_of_nonneg (hl i)]
  calc
    _ ≤ l i * (|d i| + |(v (x i) - 4/5) * w (x i) * l i|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (hl i)
    _ ≤ l i * (2 * w (x i) * l i + 1 * w (x i) * l i) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hl i), abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (add_le_add (hd i)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv hw) (hl i))) (hl i)
    _ = _ := by ring

theorem diagDefect_integrable
    (mx : Measurable X) (ml : Measurable L) (mz : Measurable Z)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| ≤ 1) (hl : ∀ᵐ z ∂μ, ∀ i, 0 ≤ L z i)
    (hd : ∀ᵐ z ∂μ, ∀ i, |Z z i| ≤ 2 * w (X z i) * L z i)
    (hM : Integrable (fun z => weightedSq (X z) (L z)) μ) :
    Integrable (fun z => diagDefect (X z) (L z) (Z z)) μ := by
  refine (hM.const_mul 3).mono' (Measurable.aestronglyMeasurable ?_) ?_
  · unfold diagDefect v w
    fun_prop
  · filter_upwards [hx, hl, hd] with z hxz hlz hdz
    rw [Real.norm_eq_abs]
    exact diagDefect_le hxz hlz hdz

theorem lambdaBlock_integrable
    (mx : Measurable X) (ml : Measurable L) (my : Measurable Y) (mz : Measurable Z)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| ≤ 1) (hl : ∀ᵐ z ∂μ, ∀ i, 0 ≤ L z i)
    (hd : ∀ᵐ z ∂μ, ∀ i, |Z z i| ≤ 2 * w (X z i) * L z i)
    (hJ : Integrable (fun z => coupling (X z) (L z) (Y z)) μ)
    (hZ : Integrable (fun z => diagDefect (X z) (L z) (Z z)) μ)
    (hU : Integrable (fun z => weightedTest evenTest (X z) (L z)) μ) :
    Integrable (fun z => lambdaBlock (X z) (L z) (Y z) (Z z)) μ := by
  refine (((hJ.const_mul 4).add (hZ.const_mul 2)).add hU.abs).mono'
    (Measurable.aestronglyMeasurable ?_) ?_
  · unfold lambdaBlock w
    fun_prop
  · filter_upwards [hx, hl, hd] with z hxz hlz hdz
    simp only [Real.norm_eq_abs, Pi.add_apply]
    exact (abs_sub_abs_le_abs_sub _ _).trans (lambdaBlock_le hxz hlz hdz (Y z)) |>
      sub_le_iff_le_add.mp

def scale (m : ℝ) (ρ : ι → ℝ) : ℝ := Real.sqrt m * delta ρ

def diagOf (Λ : Ω → ι → ι → ℝ) (z : Ω) (i : ι) : ℝ := Λ z i i

/-- §5. Inputs are the exact integrated identities and the
earlier estimates evaluated on these tests. Uo and Ue include the test
norms (at most 9/7 and 8/5 respectively). The two cubic errors need only
control the expectation of the absolute value of the whole double sum. -/
theorem inertia_of_divergences [IsProbabilityMeasure μ]
    {D k m M T Uo Ue Co Ce : ℝ}
    (hm : 0 ≤ m) (hm1 : m ≤ 1) (hT : 0 ≤ T)
    (mx : Measurable X) (ml : Measurable L) (my : Measurable Y)
    (mz : Measurable (diagOf Λ))
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| ≤ 1) (hl : ∀ᵐ z ∂μ, ∀ i, 0 ≤ L z i)
    (hd : ∀ᵐ z ∂μ, ∀ i, |diagOf Λ z i| ≤ 2 * w (X z i) * L z i)
    (htr : ∀ᵐ z ∂μ, traceWL (X z) (L z) = k)
    (hmain : D = (∫ z, diagonal (X z) (L z) ∂μ) + 2 * ∫ z, mixed (X z) (Y z) ∂μ)
    (hodd : (∫ z, oddField (X z) (L z) ∂μ) =
      (∫ z, weightedTest oddTest (X z) (L z) ∂μ) +
      2 * (∫ z, oddCross (X z) (L z) (Y z) ∂μ) +
      2 * ∫ z, cubic (X z) h (P z) (R z) ∂μ)
    (heven : (∫ z, evenField (X z) (Y z) ∂μ) =
      (∫ z, evenCross (X z) (L z) (Y z) ∂μ) +
      2 * (∫ z, evenSquare (X z) (Y z) ∂μ) -
      (∫ z, lambdaBlock (X z) (L z) (Y z) (diagOf Λ z) ∂μ) -
      2 * ∫ z, cubic (X z) id (P z) (fun i j => Λ z j i) ∂μ)
    (hM : Integrable (fun z => weightedSq (X z) (L z)) μ)
    (hY : Integrable (fun z => weightedSq (X z) (Y z)) μ)
    (hM' : (∫ z, weightedSq (X z) (L z) ∂μ) ≤ M * delta ρ)
    (hY' : (∫ z, weightedSq (X z) (Y z) ∂μ) ≤ T * m * delta ρ)
    (huo : |(∫ z, weightedTest oddTest (X z) (L z) ∂μ) - leading ρ oddTest| ≤
      Uo * scale m ρ)
    (hue : |(∫ z, weightedTest evenTest (X z) (L z) ∂μ) - leading ρ evenTest| ≤
      Ue * scale m ρ)
    (hf : (∫ z, diagDefect (X z) (L z) (diagOf Λ z) ∂μ) ≤ F * scale m ρ)
    (hco : (∫ z, |cubic (X z) h (P z) (R z)| ∂μ) ≤ Co * scale m ρ)
    (hce : (∫ z, |cubic (X z) id (P z) (fun i j => Λ z j i)| ∂μ) ≤ Ce * scale m ρ) :
    |D - (2 / 5 * k + 18 / 175 * delta ρ)| ≤
      (3 / 5 * Uo + 1 / 2 * Ue + 21 / 5 * Real.sqrt (M * T) + T + F +
        6 / 5 * Co + Ce) * scale m ρ := by
  have hi := oddField_integrable mx ml hx hl htr
  have hJ := coupling_integrable hx hl (Y := Y)
    (Measurable.aestronglyMeasurable (by unfold coupling w; fun_prop)) hM hY
  have hZ := diagDefect_integrable mx ml mz hx hl hd hM
  have hU := weightedTest_integrable (b := evenTest)
    (by unfold evenTest v w; fun_prop) (fun _ ht => abs_evenTest_le ht) mx ml hx hM
  have hB := lambdaBlock_integrable mx ml my mz hx hl hd hJ hZ hU
  have hj : (∫ z, coupling (X z) (L z) (Y z) ∂μ) ≤ Real.sqrt (M * T) * scale m ρ :=
    coupling_bound hm hx hJ hM hY hM' hY'
  have hq : (∫ z, weightedSq (X z) (Y z) ∂μ) ≤ T * scale m ρ := by
    have hs : m ≤ Real.sqrt m := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt hm]
      nlinarith
    unfold scale
    rw [← mul_assoc]
    exact hY'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs hT) (delta_nonneg _))
  have ho := oddField_bound hx hl hJ hodd huo hj hco
  have he := evenField_bound hx hl hd hJ hY hZ hB hU heven hue hj hq hf hce
  refine (inertia_of_fields htr hi hmain ho he).trans (le_of_eq ?_)
  ring

end Estimates

end CubeSections.Inertia

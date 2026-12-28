-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeSections.Analysis

@[expose] public section

noncomputable section

namespace CubeSections.Endpoint

open MeasureTheory Set Filter
open scoped ContDiff Topology

/-!
# Endpoint tests and the first volume correction

Section 7. A profile is the density of an absolute
coordinate on [0,1]. All profiles constructed below extend smoothly to ℝ.

* `test_formula`, `alpha_exact` and `beta_exact` give the rescaled test
  and the two polynomial identities in the inward variable.
* `endpoint_identity` transfers six derivatives from the correction to
  the profile. `endpoint_remainder` bounds the resulting integral by
  d^5 times a local sixth derivative bound divided by 45.
* `isTest` and `size_le` use the test and norm definitions from Defs.
* `profile_norm` and `tilted_eq_pair` follow by exchanging one coordinate
  with an auxiliary uniform variable. `profile_sixth` uses Gaussian translates.
* `pointwise_heat_of_tilted` supplies the positive-time estimate.
  `volume_of_tilted` integrates it with the differential heat identity.
  `volume_of_marginal` also handles the zero-time branch in the input law.
-/

def L (g : ℝ → ℝ) : ℝ := (∫ t in (0:ℝ)..1, g t) - g 1 + deriv g 1 / 3

def pair (p g : ℝ → ℝ) : ℝ := ∫ t in (0:ℝ)..1, p t * g t

def width (s : ℝ) := min 1 (Real.sqrt s) / 2

lemma width_pos {s : ℝ} (hs : 0 < s) : 0 < width s := by
  unfold width
  positivity

lemma width_le (s : ℝ) : width s ≤ 1/2 :=
  div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)

variable {ι : Type*} [Fintype ι]

theorem endlinear (g : ι → ℝ → ℝ) {k J s : ℝ}
    (hmass : ∀ i, (∫ t in (0:ℝ)..1, g i t) = 1)
    (hj : ∑ i, -deriv (g i) 1 = J)
    (hl : ∑ i, (1 - g i 1) = k - s * J) :
    ∑ i, L (g i) = k - (s + 1/3) * J := by
  simp only [L, hmass, Finset.sum_add_distrib, ← Finset.sum_div, hl]
  rw [Finset.sum_neg_distrib] at hj
  linarith

theorem sum_endpoint (g : ι → ℝ → ℝ) (p : ℝ → ℝ) (ρ : ι → ℝ)
    {m δ s d E : ℝ} (hs : 0 < s) (hd : 0 < d) (hE : 0 ≤ E)
    (hm : ∀ i, ρ i ≤ m) (hδ : ∑ i, ρ i ^ 2 = δ)
    (he : ∀ i, |pair p (g i) - L (g i)| ≤ E * d ^ 5 * (ρ i / s) ^ 3) :
    |∑ i, pair p (g i) - ∑ i, L (g i)| ≤ E * d ^ 5 * m * δ / s ^ 3 := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, E * d ^ 5 * m * ρ i ^ 2 / s ^ 3 := by
      refine Finset.sum_le_sum fun i _ => (he i).trans ?_
      rw [div_pow, ← mul_div_assoc, pow_succ (ρ i) 2]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [mul_comm (ρ i ^ 2), ← mul_assoc]
      gcongr
      exact hm i
    _ = _ := by rw [← Finset.sum_div, ← Finset.mul_sum, hδ]

/-- The marginal coefficient after taking the fourth moment of the test. -/
lemma main_term {s δ : ℝ} (hs : 0 < s) :
    9 / (8 * (1 + 3*s)^2) * (δ * (8/15)) = δ / (15 * (s + 1/3)^2) := by
  field_simp
  ring

/-- Pointwise heat error with the two sources of error kept separate.
The marginal bound may discard its extra factor of (1+3s)^{-1/2}. -/
theorem heat_error {s d m δ k J T A B : ℝ}
    (hs : 0 < s) (hd : 0 < d)
    (he : |T - (k - (s + 1/3) * J)| ≤ B * d^5 * m * δ / s^3)
    (ha : |T - 9 / (8 * (1 + 3*s)^2) * (δ * (8/15))| ≤
      A * Real.sqrt m * δ / (d * (1+3*s)^2)) :
    |J - k / (s + 1/3) + δ / (15 * (s + 1/3)^3)| ≤
      δ * (A * Real.sqrt m / (9*d*(s+1/3)^3) + B * m * d^5 / (s^3*(s+1/3))) := by
  rw [main_term hs] at ha
  have hσ : 0 < s + 1/3 := by positivity
  have h := (abs_sub_le (δ / (15 * (s + 1/3)^2)) T (k - (s+1/3)*J)).trans
    (add_le_add ((abs_sub_comm _ _).le.trans ha) he)
  calc
    _ = |δ / (15 * (s + 1/3)^2) - (k - (s + 1/3)*J)| / (s+1/3) := by
      conv_rhs => arg 2; rw [← abs_of_pos hσ]
      rw [← abs_div]
      congr 1
      field_simp
      ring
    _ ≤ _ := (div_le_div_of_nonneg_right h hσ.le).trans (by
      apply le_of_eq
      field_simp
      ring)

/-- The envelope used for integrating the pointwise bound. -/
def envelope (s : ℝ) : ℝ := if s ≤ 1 then Real.sqrt s else s^3

theorem scale_error {s m δ A B : ℝ} (hs : 0 < s) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    δ * (A * Real.sqrt m / (9*width s*(s+1/3)^3) +
      B * m * width s^5 / (s^3*(s+1/3))) ≤
      (6*A + 3*B) * Real.sqrt m * δ / envelope s := by
  have hsm : m ≤ Real.sqrt m := Real.le_sqrt_of_sq_le (by nlinarith)
  have hσ : 1/3 ≤ s + 1/3 := by linarith
  have hσ' : s ≤ s + 1/3 := by linarith
  have hsqrt := Real.sq_sqrt hs.le
  unfold width envelope
  split_ifs with h
  · rw [min_eq_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa⟩)]
    calc
      _ ≤ δ * (A * Real.sqrt m / (9*(Real.sqrt s/2)*(1/3)^3) +
          B * Real.sqrt m * (Real.sqrt s/2)^5 / (s^3*(1/3))) := by gcongr
      _ = (6*A + 3/32*B) * Real.sqrt m * δ / Real.sqrt s := by
        have hp : 0 < Real.sqrt s := by positivity
        generalize Real.sqrt s = x at hsqrt hp ⊢
        rw [← hsqrt]
        field_simp
        ring
      _ ≤ _ := by gcongr; norm_num
  · have h1 : 1 ≤ s := by linarith
    rw [min_eq_left (Real.le_sqrt_of_sq_le (by simpa using h1))]
    calc
      _ ≤ δ * (A * Real.sqrt m / (9*(1/2)*s^3) +
          B * Real.sqrt m * (1/2)^5 / (s^3*(1/3))) := by gcongr
      _ = (2/9*A + 3/32*B) * Real.sqrt m * δ / s^3 := by ring
      _ ≤ _ := by gcongr <;> norm_num

/-! A cutoff times the degree-five and degree-four endpoint monomials.
We transfer six derivatives by parts, so the remainder needs no choice of
Taylor points and only uses the sixth derivative on the endpoint strip. -/

def base (n : ℕ) (c x : ℝ) : ℝ :=
  Real.smoothTransition (4*x + 3) * (c * x^n)

/-- On the right of the cutoff, the fifth and fourth derivatives at one
are -1 and -1/3. These supply the two endpoint terms after integration by parts. -/
def kernel (d t : ℝ) : ℝ :=
  d^5 * base 5 (-1/120) (d⁻¹ * (t-1)) + d^4 * base 4 (-1/72) (d⁻¹ * (t-1))

def correction (d : ℝ) := iteratedDeriv 6 (kernel d)

def test (d t : ℝ) := 1 + correction d t + correction d (-t)

theorem base_smooth (n : ℕ) (c : ℝ) : ContDiff ℝ ∞ (base n c) := by
  unfold base
  exact (Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞
    (fun x : ℝ => 4*x+3))).mul (by fun_prop)

theorem kernel_smooth (d : ℝ) : ContDiff ℝ ∞ (kernel d) := by
  unfold kernel
  have h := base_smooth 5 (-1/120)
  have h' := base_smooth 4 (-1/72)
  fun_prop

lemma smooth_iter {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

lemma correction_smooth (d : ℝ) : ContDiff ℝ ∞ (correction d) :=
  smooth_iter (kernel_smooth d) 6

lemma test_smooth (d : ℝ) : ContDiff ℝ ∞ (test d) := by
  unfold test
  have h := correction_smooth d
  fun_prop

lemma test_even (d : ℝ) : Function.Even (test d) := by
  intro x
  simp only [test, neg_neg]
  ring

lemma kernel_vanish {d t : ℝ} (hd : 0 < d) (ht : t ≤ 1-d) (n : ℕ) :
    iteratedDeriv n (kernel d) t = 0 := by
  have h : kernel d =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [gt_mem_nhds (show t < 1-3*d/4 by linarith)] with x hx
    have harg : d⁻¹ * (x-1) ≤ -3/4 := by
      rw [inv_mul_le_iff₀ hd]
      linarith
    simp [kernel, base, Real.smoothTransition.zero_of_nonpos
      (show 4 * (d⁻¹ * (x-1)) + 3 ≤ 0 by linarith)]
  rw [h.iteratedDeriv_eq n]
  simp

lemma kernel_jet {d : ℝ} (hd : 0 < d) (n : ℕ) :
    iteratedDeriv n (kernel d) 1 =
      (-1/120) * ((5 : ℕ).descFactorial n * (0:ℝ)^(5-n)) +
      (-1/72) * ((4 : ℕ).descFactorial n * (0:ℝ)^(4-n)) := by
  have h : kernel d =ᶠ[𝓝 1] (fun x => (-1/120)*(x-1)^5 + (-1/72)*(x-1)^4) := by
    filter_upwards [lt_mem_nhds (show 1-d/2 < 1 by linarith)] with x hx
    have harg : -1/2 ≤ d⁻¹ * (x-1) := by
      rw [le_inv_mul_iff₀ hd]
      linarith
    simp only [kernel, base, Real.smoothTransition.one_of_one_le
      (show 1 ≤ 4 * (d⁻¹ * (x-1)) + 3 by linarith), one_mul]
    field_simp
  rw [h.iteratedDeriv_eq n]
  change iteratedDeriv n ((fun x : ℝ => (-1/120)*(x-1)^5) +
    (fun x => (-1/72)*(x-1)^4)) 1 = _
  rw [iteratedDeriv_add (by fun_prop) (by fun_prop),
    iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_const_mul _ (by fun_prop)]
  rw [iteratedDeriv_comp_sub_const n (fun x : ℝ => x^5),
    iteratedDeriv_comp_sub_const n (fun x : ℝ => x^4)]
  simp only [sub_self, iteratedDeriv_pow]

lemma pair_comm (f g : ℝ → ℝ) : pair f g = pair g f := by
  simp only [pair, mul_comm]

lemma jet_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f) {n : ℕ} (hn : n < 6) (x : ℝ) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n+1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv n (by exact_mod_cast hn) x).hasDerivAt

lemma jet_int {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f) {n : ℕ} (hn : n < 6) :
    IntervalIntegrable (iteratedDeriv (n+1) f) volume 0 1 :=
  (hf.continuous_iteratedDeriv _ (by exact_mod_cast Nat.succ_le_of_lt hn)).intervalIntegrable _ _

lemma transfer {g : ℝ → ℝ} (hg : ContDiff ℝ 6 g) {d : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1) (j k : ℕ) (hj : j < 6) (hk : k < 6) :
    pair (iteratedDeriv j g) (iteratedDeriv (k+1) (kernel d)) =
      iteratedDeriv j g 1 * iteratedDeriv k (kernel d) 1 -
        pair (iteratedDeriv (j+1) g) (iteratedDeriv k (kernel d)) := by
  have hf : ContDiff ℝ 6 (kernel d) := (kernel_smooth d).of_le (by simp)
  unfold pair
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => jet_deriv hg hj x) (fun x _ => jet_deriv hf hk x)
    (jet_int hg hj) (jet_int hf hk),
    kernel_vanish hd (show (0:ℝ) ≤ 1-d by linarith), mul_zero, sub_zero]

theorem correction_identity {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 6 g) :
    pair (correction d) g =
      -g 1 + deriv g 1 / 3 + pair (kernel d) (iteratedDeriv 6 g) := by
  have h := transfer hg hd hd'
  rw [pair_comm, pair_comm (kernel d)]
  change pair (iteratedDeriv 0 g) (iteratedDeriv 6 (kernel d)) = _
  rw [h 0 5 (by decide) (by decide), h 1 4 (by decide) (by decide),
    h 2 3 (by decide) (by decide), h 3 2 (by decide) (by decide),
    h 4 1 (by decide) (by decide), h 5 0 (by decide) (by decide)]
  norm_num [kernel_jet hd, Nat.descFactorial, iteratedDeriv_one]
  ring

lemma test_nonneg_arg {d t : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (ht : 0 ≤ t) :
    test d t = 1 + correction d t := by
  unfold test correction
  rw [kernel_vanish hd (show -t ≤ 1-d by linarith), add_zero]

theorem endpoint_identity {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 6 g) :
    pair (test d) g - L g = pair (kernel d) (iteratedDeriv 6 g) := by
  have h : pair (test d) g = (∫ t in (0:ℝ)..1, g t) + pair (correction d) g := by
    unfold pair
    rw [← intervalIntegral.integral_add (g := fun t => correction d t * g t)
      (hg.continuous.intervalIntegrable _ _)
      (((correction_smooth d).continuous.mul hg.continuous).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp only [test_nonneg_arg hd hd' ht.1, add_mul, one_mul]
  rw [h, correction_identity hd hd' hg, L]
  ring

theorem exact_of_sixth_zero {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 6 g) (h6 : ∀ t, iteratedDeriv 6 g t = 0) :
    pair (test d) g = L g := by
  rw [← sub_eq_zero, endpoint_identity hd hd' hg]
  simp [pair, h6]

lemma poly_iter (q : Polynomial ℝ) (n : ℕ) :
    iteratedDeriv n (fun x => q.eval x) =
      fun x => (Polynomial.derivative^[n] q).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext x
    exact Polynomial.deriv _

theorem polynomial_exact {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (q : Polynomial ℝ) (hq : q.natDegree ≤ 5) :
    pair (test d) (fun x => q.eval x) = L (fun x => q.eval x) := by
  apply exact_of_sixth_zero hd hd'
  · simpa using (q.contDiff_aeval (𝕜 := ℝ) 6)
  · intro x
    rw [poly_iter, Polynomial.iterate_derivative_eq_zero (show q.natDegree < 6 by omega)]
    simp

theorem monomial_exact {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (n : ℕ) (hn : n ≤ 5) :
    pair (test d) (fun t => t^n) = 1 / (n+1 : ℝ) - 1 + n / 3 := by
  have he := polynomial_exact hd hd' (Polynomial.X ^ n)
    (by simpa using hn)
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at he
  have hder : deriv (fun x : ℝ => x^n) 1 = (n:ℝ) * (1:ℝ)^(n-1) * 1 :=
    ((hasDerivAt_id' (1:ℝ)).pow n).deriv
  rw [he, L, integral_pow, hder]
  simp

def mean (f : ℝ → ℝ) := (∫ x in (-1:ℝ)..1, f x) / 2

lemma mean_even {f : ℝ → ℝ} (hc : Continuous f) (he : Function.Even f) :
    mean f = ∫ t in (0:ℝ)..1, f t := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := 1) f
  simp only [he _, neg_zero] at h
  unfold mean
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1), ← h]
  ring

lemma moment_even {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (n : ℕ)
    (hn : n ≤ 5) (he : Even n) :
    mean (fun t => t^n * test d t) = 1 / (n+1 : ℝ) - 1 + n / 3 := by
  rw [mean_even (f := fun t => t^n * test d t) ((continuous_id.pow n).mul (test_smooth d).continuous)
    (by intro t; simp only [test_even d t, he.neg_pow]), ← monomial_exact hd hd' n hn, pair_comm]
  rfl

lemma moment_zero {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) : mean (test d) = 0 := by
  simpa using moment_even hd hd' 0 (by decide) (by decide)

lemma moment_two {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) :
    mean (fun t => t^2 * test d t) = 0 := by
  rw [moment_even hd hd' 2 (by decide) (by decide)]
  norm_num

lemma moment_four {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) :
    mean (fun t => t^4 * test d t) = 8/15 := by
  rw [moment_even hd hd' 4 (by decide) (by decide)]
  norm_num

lemma strip_arg {d t : ℝ} (hd : 0 < d) (ht : t ∈ Icc (1-d) 1) :
    d⁻¹ * (t-1) ∈ Icc (-1:ℝ) 0 := by
  rw [mem_Icc, le_inv_mul_iff₀ hd, inv_mul_le_iff₀ hd]
  constructor <;> linarith [ht.1, ht.2]

lemma base_abs (n : ℕ) (c : ℝ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 0) :
    |base n c x| ≤ |c| := by
  have hx' : |x| ≤ 1 := abs_le.mpr ⟨hx.1, hx.2.trans zero_le_one⟩
  rw [base, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _), abs_mul, abs_pow]
  exact (mul_le_of_le_one_left (by positivity) (Real.smoothTransition.le_one _)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx'))

lemma kernel_abs {d t : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (ht : t ∈ Icc (1-d) 1) :
    |kernel d t| ≤ d^4 / 45 := by
  have hu := strip_arg hd ht
  unfold kernel
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul (d^4), abs_of_pos (show 0 < d^5 by positivity),
    abs_of_pos (show 0 < d^4 by positivity)]
  calc
    _ ≤ d^4 * |(-1/120 : ℝ)| + d^4 * |(-1/72 : ℝ)| := by
      exact add_le_add (mul_le_mul (pow_le_pow_of_le_one hd.le hd' (by decide : 4 ≤ 5))
        (base_abs _ _ hu) (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left (base_abs _ _ hu) (by positivity))
    _ = _ := by norm_num; ring

theorem endpoint_remainder {d M : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 6 g)
    (hM : ∀ t ∈ Icc (1-d) 1, |iteratedDeriv 6 g t| ≤ M) :
    |pair (test d) g - L g| ≤ d^5 * M / 45 := by
  rw [endpoint_identity hd hd' hg, pair]
  have hc : Continuous (fun t => kernel d t * iteratedDeriv 6 g t) :=
    (kernel_smooth d).continuous.mul (hg.continuous_iteratedDeriv _ (by norm_num))
  have hz : (∫ t in (0:ℝ)..1-d, kernel d t * iteratedDeriv 6 g t) = 0 := by
    conv_rhs => rw [← intervalIntegral.integral_zero (a := 0) (b := 1-d) (μ := volume) (E := ℝ)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith : 0 ≤ 1-d)] at ht
    have h : kernel d t = 0 := kernel_vanish hd ht.2 0
    simp only [h, zero_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (1-d)) (hc.intervalIntegrable _ 1), hz, zero_add, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := d^4 / 45 * M) ?_).trans ?_
  · intro t ht
    rw [uIoc_of_le (by linarith : 1-d ≤ 1)] at ht
    have ht' : t ∈ Icc (1-d) 1 := ⟨ht.1.le, ht.2⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (kernel_abs hd hd' ht') (hM t ht') (abs_nonneg _) (by positivity)
  · rw [show 1 - (1-d) = d by ring, abs_of_pos hd]
    exact le_of_eq (by ring)

/-! The two terms of the marginal norm. -/

lemma kernel_scale (d t : ℝ) (j : ℕ) :
    iteratedDeriv j (kernel d) t =
      d^5 * ((d⁻¹)^j * iteratedDeriv j (base 5 (-1/120)) (d⁻¹ * (t-1))) +
      d^4 * ((d⁻¹)^j * iteratedDeriv j (base 4 (-1/72)) (d⁻¹ * (t-1))) := by
  have h₅ : ContDiff ℝ j (base 5 (-1/120)) := (base_smooth _ _).of_le (by simp)
  have h₄ : ContDiff ℝ j (base 4 (-1/72)) := (base_smooth _ _).of_le (by simp)
  change iteratedDeriv j ((fun x => d^5 * base 5 (-1/120) (d⁻¹ * (x-1))) +
    (fun x => d^4 * base 4 (-1/72) (d⁻¹ * (x-1)))) t = _
  rw [iteratedDeriv_add (by fun_prop) (by fun_prop), iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const j
      (fun x => base 5 (-1/120) (d⁻¹*x)), iteratedDeriv_comp_sub_const j
      (fun x => base 4 (-1/72) (d⁻¹*x)), iteratedDeriv_comp_const_mul h₅,
    iteratedDeriv_comp_const_mul h₄]

/-! The two individual smooth kernels for the endpoint derivative.
Their supports are contained in the same fixed compact subinterval of (0,1).
The unscaled seed is written in the inward endpoint variable u. -/

def seed (n : ℕ) (c u : ℝ) := base n c (-u)

def strip (n : ℕ) (c : ℝ) := iteratedDeriv 6 (seed n c)

abbrev alpha := strip 5 (-1/120)
abbrev beta := strip 4 (-1/72)

lemma seed_smooth (n : ℕ) (c : ℝ) : ContDiff ℝ ∞ (seed n c) :=
  (base_smooth n c).comp (by fun_prop : ContDiff ℝ ∞ (fun u : ℝ => -u))

theorem strip_smooth (n : ℕ) (c : ℝ) : ContDiff ℝ ∞ (strip n c) :=
  smooth_iter (seed_smooth n c) 6

lemma seed_left (n j : ℕ) (c : ℝ) {u : ℝ} (hu : u < 1/2) :
    iteratedDeriv j (seed n c) u =
      c * ((-1)^j * ((n.descFactorial j : ℝ) * (-u)^(n-j))) := by
  have h : seed n c =ᶠ[𝓝 u] (fun t => c * (-t)^n) := by
    filter_upwards [gt_mem_nhds hu] with t ht
    simp only [seed, base, Real.smoothTransition.one_of_one_le
      (show 1 ≤ 4 * (-t) + 3 by linarith), one_mul]
  rw [h.iteratedDeriv_eq j, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_neg j (fun x : ℝ => x^n), smul_eq_mul, iteratedDeriv_pow]

lemma seed_right (n j : ℕ) (c : ℝ) {u : ℝ} (hu : 3/4 < u) :
    iteratedDeriv j (seed n c) u = 0 := by
  have h : seed n c =ᶠ[𝓝 u] (fun _ => 0) := by
    filter_upwards [lt_mem_nhds hu] with t ht
    simp only [seed, base, Real.smoothTransition.zero_of_nonpos
      (show 4 * (-t) + 3 ≤ 0 by linarith), zero_mul]
  rw [h.iteratedDeriv_eq j]
  simp

theorem strip_support {n : ℕ} (hn : n < 6) (c : ℝ) :
    tsupport (strip n c) ⊆ Icc (1/2:ℝ) (3/4) := by
  apply closure_minimal _ isClosed_Icc
  intro u hu
  change strip n c u ≠ 0 at hu
  constructor
  · by_contra! h
    exact hu (by rw [strip, seed_left n 6 c h, Nat.descFactorial_of_lt hn]; simp)
  · exact le_of_not_gt (fun h => hu (seed_right n 6 c h))

theorem strip_compact {n : ℕ} (hn : n < 6) (c : ℝ) : HasCompactSupport (strip n c) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (strip_support hn c)

lemma strip_eq (n : ℕ) (c u : ℝ) :
    strip n c u = iteratedDeriv 6 (base n c) (-u) := by
  unfold strip seed
  rw [iteratedDeriv_comp_neg]
  norm_num

theorem test_formula {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (t : ℝ) :
    test d t = 1 + d⁻¹ * alpha ((1-|t|)/d) + (d⁻¹)^2 * beta ((1-|t|)/d) := by
  have ht : test d t = test d |t| := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, test_even d t]
  rw [ht, test_nonneg_arg hd hd' (abs_nonneg _), correction, kernel_scale,
    alpha, beta, strip_eq, strip_eq, show -((1-|t|)/d) = d⁻¹*(|t|-1) by ring]
  field_simp
  ring

private lemma transfer_seed (n : ℕ) (c : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 6 g)
    (j k : ℕ) (hj : j < 6) (hk : k < 6) :
    pair (iteratedDeriv j g) (iteratedDeriv (k+1) (seed n c)) =
      -(iteratedDeriv j g 0 * iteratedDeriv k (seed n c) 0) -
        pair (iteratedDeriv (j+1) g) (iteratedDeriv k (seed n c)) := by
  have hf : ContDiff ℝ 6 (seed n c) := (seed_smooth n c).of_le (by simp)
  unfold pair
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => jet_deriv hg hj x) (fun x _ => jet_deriv hf hk x)
    (jet_int hg hj) (jet_int hf hk), seed_right n k c (by norm_num : (3:ℝ)/4 < 1),
    mul_zero, zero_sub]

private lemma strip_polynomial {n : ℕ} (hn : 4 ≤ n) (c : ℝ)
    (q : Polynomial ℝ) (hq : q.natDegree ≤ 5) :
    pair (strip n c) (fun x => q.eval x) =
      -(q.eval 0 * iteratedDeriv 5 (seed n c) 0) +
        q.derivative.eval 0 * iteratedDeriv 4 (seed n c) 0 := by
  let g := fun x : ℝ => q.eval x
  have hg : ContDiff ℝ 6 g := by simpa using q.contDiff_aeval (𝕜 := ℝ) 6
  have h6 : iteratedDeriv 6 g = fun _ => 0 := by
    unfold g
    rw [poly_iter, Polynomial.iterate_derivative_eq_zero (show q.natDegree < 6 by omega)]
    simp
  have hj (j : ℕ) (hj : j < 4) : iteratedDeriv j (seed n c) 0 = 0 := by
    rw [seed_left n j c (by norm_num : (0:ℝ) < 1/2)]
    simp [zero_pow (show n-j ≠ 0 by omega)]
  have h := transfer_seed n c hg
  rw [pair_comm]
  change pair (iteratedDeriv 0 g) (iteratedDeriv 6 (seed n c)) = _
  rw [h 0 5 (by decide) (by decide), h 1 4 (by decide) (by decide),
    h 2 3 (by decide) (by decide), h 3 2 (by decide) (by decide),
    h 4 1 (by decide) (by decide), h 5 0 (by decide) (by decide),
    hj 3 (by decide), hj 2 (by decide), hj 1 (by decide), hj 0 (by decide), h6]
  simp [pair, g, iteratedDeriv_one, Polynomial.deriv, sub_eq_add_neg]

theorem alpha_exact (q : Polynomial ℝ) (hq : q.natDegree ≤ 5) :
    pair alpha (fun x => q.eval x) = -q.eval 0 := by
  rw [alpha, strip_polynomial (by decide : 4 ≤ 5) _ q hq]
  norm_num [seed_left _ _ _ (by norm_num : (0:ℝ) < 1/2), Nat.descFactorial]

theorem beta_exact (q : Polynomial ℝ) (hq : q.natDegree ≤ 5) :
    pair beta (fun x => q.eval x) = -q.derivative.eval 0 / 3 := by
  rw [beta, strip_polynomial (by decide : 4 ≤ 4) _ q hq]
  norm_num [seed_left _ _ _ (by norm_num : (0:ℝ) < 1/2), Nat.descFactorial]
  ring

theorem kernel_bound (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ d, 0 < d → d ≤ 1 → ∀ t ≤ 1,
    |iteratedDeriv j (kernel d) t| ≤ C * d^4 / d^j := by
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 0)).exists_bound_of_continuousOn
    (smooth_iter (base_smooth 5 (-1/120)) j).continuous.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 0)).exists_bound_of_continuousOn
    (smooth_iter (base_smooth 4 (-1/72)) j).continuous.continuousOn
  refine ⟨|A| + |B|, by positivity, fun d hd hd' t ht => ?_⟩
  rcases le_total t (1-d) with h | h
  · rw [kernel_vanish hd h, abs_zero]
    positivity
  have hu := strip_arg hd (show t ∈ Icc (1-d) 1 from ⟨h, ht⟩)
  have ha := (hA _ hu).trans (le_abs_self A)
  have hb := (hB _ hu).trans (le_abs_self B)
  rw [Real.norm_eq_abs] at ha hb
  rw [kernel_scale]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, abs_pow, abs_inv, abs_of_pos hd]
  calc
    _ ≤ d^4 * ((d⁻¹)^j * |A|) + d^4 * ((d⁻¹)^j * |B|) := by
      have hpow := pow_le_pow_of_le_one hd.le hd' (by decide : 4 ≤ 5)
      gcongr
    _ = _ := by rw [inv_pow, div_eq_mul_inv]; ring

def anti (d t : ℝ) :=
  t + iteratedDeriv 5 (kernel d) t - iteratedDeriv 5 (kernel d) (-t)

lemma anti_deriv (d t : ℝ) : HasDerivAt (anti d) (test d t) t := by
  have h := jet_deriv (f := kernel d) ((kernel_smooth d).of_le (by simp)) (by decide : 5 < 6)
  have he := ((hasDerivAt_id' t).add (h t)).sub ((h (-t)).comp t (hasDerivAt_neg' t))
  simp only [mul_neg_one, sub_neg_eq_add] at he
  exact he

lemma integral_test (d b : ℝ) :
    (∫ t in (-1:ℝ)..b, test d t) = anti d b - anti d (-1) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => anti_deriv d t)
    ((test_smooth d).continuous.intervalIntegrable _ _)

def K (j : ℕ) := (kernel_bound j).choose

lemma K_nonneg (j : ℕ) : 0 ≤ K j := (kernel_bound j).choose_spec.1

lemma K_le {d t : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (ht : t ≤ 1) (j : ℕ) :
    |iteratedDeriv j (kernel d) t| ≤ K j * d^4 / d^j :=
  (kernel_bound j).choose_spec.2 d hd hd' t ht

lemma anti_bound {d t : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (ht : t ∈ Icc (-1:ℝ) 1) :
    |anti d t| ≤ (1 + 2*K 5)/d := by
  have ht' : -t ≤ 1 := by linarith [ht.1]
  unfold anti
  calc
    _ ≤ |t| + |iteratedDeriv 5 (kernel d) t| + |iteratedDeriv 5 (kernel d) (-t)| :=
      (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ 1/d + K 5 * d^4 / d^5 + K 5 * d^4 / d^5 :=
      add_le_add (add_le_add ((abs_le.mpr ht).trans ((le_div_iff₀ hd).mpr (by linarith)))
        (K_le hd hd' ht.2 5)) (K_le hd hd' ht' 5)
    _ = _ := by field_simp; ring

def primitiveConst := 2*(1 + 2*K 5)

theorem primitive_bound {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (b : ℝ)
    (hb : b ∈ Icc (-1:ℝ) 1) :
    |∫ t in (-1:ℝ)..b, test d t| ≤ primitiveConst / d := by
  rw [integral_test]
  refine (abs_sub _ _).trans ((add_le_add (anti_bound hd hd' hb)
    (anti_bound hd hd' (show (-1:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num))).trans ?_)
  unfold primitiveConst
  exact le_of_eq (by ring)

def weightConst := 1 + 2*K 6

lemma weighted_right {d t : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (ht : t ∈ Icc (0:ℝ) 1) :
    |(1-t^2) * test d t| ≤ weightConst / d := by
  have hw : 0 ≤ 1-t^2 := sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)
  have hw' : 1-t^2 ≤ 1/d := (sub_le_self _ (sq_nonneg t)).trans
    ((le_div_iff₀ hd).mpr (by linarith))
  have hK := K_nonneg 6
  rw [test_nonneg_arg hd hd' ht.1, mul_add, mul_one, weightConst, add_div]
  refine (abs_add_le _ _).trans (add_le_add (by rwa [abs_of_nonneg hw]) ?_)
  rcases le_total t (1-d) with h | h
  · rw [correction, kernel_vanish hd h, mul_zero, abs_zero]
    positivity
  · rw [abs_mul, abs_of_nonneg hw]
    have hw2 : 1-t^2 ≤ 2*d := by nlinarith [sq_nonneg (t-1)]
    refine (mul_le_mul hw2 (K_le hd hd' ht.2 6) (abs_nonneg _) (by positivity)).trans ?_
    exact le_of_eq (by field_simp)

theorem weighted_bound {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (t : ℝ)
    (ht : t ∈ Icc (-1:ℝ) 1) : |(1-t^2) * test d t| ≤ weightConst / d := by
  rcases le_total 0 t with h | h
  · exact weighted_right hd hd' ⟨h, ht.2⟩
  · simpa only [test_even d t, neg_sq] using weighted_right hd hd'
      (show -t ∈ Icc (0:ℝ) 1 from ⟨by linarith, by linarith [ht.1]⟩)

def normConst := weightConst + primitiveConst

lemma normConst_nonneg : 0 ≤ normConst := by
  have := K_nonneg 5
  have := K_nonneg 6
  unfold normConst primitiveConst weightConst
  positivity

/-- Definitionally the same predicate as CubeSections.IsTest in Defs. -/
def IsTest (p : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ p (Icc (-1) 1) ∧ (∀ t ∈ Icc (-1:ℝ) 1, p (-t) = p t) ∧
  mean p = 0 ∧ mean (fun t => t^2 * p t) = 0

/-- Definitionally the same size as in Defs. -/
def size (p : ℝ → ℝ) :=
  (⨆ t : Icc (-1:ℝ) 1, |(1-(t:ℝ)^2)*p t|) +
    (⨆ b : Icc (-1:ℝ) 1, |∫ t in (-1:ℝ)..(b:ℝ), p t|)

theorem isTest {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) : IsTest (test d) :=
  ⟨(test_smooth d).contDiffOn, fun t _ => test_even d t, moment_zero hd hd', moment_two hd hd'⟩

theorem size_le {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) : size (test d) ≤ normConst/d := by
  let : Nonempty (Icc (-1:ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  rw [size, normConst, add_div]
  exact add_le_add (ciSup_le fun t => weighted_bound hd hd' t t.property)
    (ciSup_le fun b => primitive_bound hd hd' b b.property)

/-- The specialization of the marginal input to a common even test. -/
def Marginal (g : ι → ℝ → ℝ) (ρ : ι → ℝ) (s m δ C : ℝ) : Prop :=
  ∀ (p : ℝ → ℝ), IsTest p →
    |∑ i, pair p (g i) - 9 / (8*(1+3*s)^2) * ∑ i, ρ i^2 * mean (fun t => t^4 * p t)| ≤
      C * size p * (Real.sqrt m * δ) / (1+3*s)^(5/2:ℝ)

/-- Apply the coordinate-wise estimate from Defs to the constant family.
The only link required here is the one-dimensional marginal formula. -/
theorem marginal_of_family [Nonempty ι] {g : ι → ℝ → ℝ} {ρ : ι → ℝ} {s m δ C : ℝ}
    (expect : ι → (ℝ → ℝ) → ℝ)
    (hdens : ∀ i p, IsTest p → expect i p = pair p (g i))
    (h : ∀ p : ι → ℝ → ℝ, (∀ i, IsTest (p i)) →
      |∑ i, expect i (p i) - 9/(8*(1+3*s)^2) * ∑ i, ρ i^2 * mean (fun u => u^4 * p i u)| ≤
        C * (⨆ i, size (p i)) * (Real.sqrt m * δ) / (1+3*s)^(5/2:ℝ)) :
    Marginal g ρ s m δ C := by
  intro p hp
  simpa only [ciSup_const, hdens _ p hp] using h (fun _ => p) (fun _ => hp)

theorem marginal_test {g : ι → ℝ → ℝ} {ρ : ι → ℝ} {s m δ C d : ℝ}
    (hs : 0 < s) (hC : 0 ≤ C) (hδ : ∑ i, ρ i^2 = δ)
    (h : Marginal g ρ s m δ C) (hd : 0 < d) (hd' : d ≤ 1) :
    |∑ i, pair (test d) (g i) - 9 / (8*(1+3*s)^2) * (δ * (8/15))| ≤
      C * normConst * Real.sqrt m * δ / (d * (1+3*s)^2) := by
  have ht := h _ (isTest hd hd')
  rw [moment_four hd hd', ← Finset.sum_mul, hδ] at ht
  have hδ' : 0 ≤ δ := hδ ▸ Finset.sum_nonneg (fun i _ => sq_nonneg (ρ i))
  have hpow : (1+3*s)^2 ≤ (1+3*s)^(5/2:ℝ) := by
    rw [← Real.rpow_natCast (1+3*s) 2]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hN := normConst_nonneg
  refine ht.trans ?_
  calc
    _ ≤ C * (normConst/d) * (Real.sqrt m * δ) / (1+3*s)^(5/2:ℝ) := by
      gcongr
      exact size_le hd hd'
    _ ≤ C * (normConst/d) * (Real.sqrt m * δ) / (1+3*s)^2 := by gcongr
    _ = _ := by field_simp

theorem endpoint_sum {g : ι → ℝ → ℝ} {ρ : ι → ℝ} {s m δ D d : ℝ}
    (hs : 0 < s) (hD : 0 ≤ D) (hm : ∀ i, ρ i ≤ m) (hδ : ∑ i, ρ i^2 = δ)
    (hg : ∀ i, ContDiff ℝ 6 (g i))
    (h6 : ∀ i, ∀ t ∈ Icc (1/2:ℝ) 1, |iteratedDeriv 6 (g i) t| ≤ D * (ρ i/s)^3)
    (hd : 0 < d) (hd' : d ≤ 1/2) :
    |∑ i, pair (test d) (g i) - ∑ i, L (g i)| ≤ (D/45) * d^5 * m * δ / s^3 := by
  apply sum_endpoint g _ ρ hs hd (by positivity) hm hδ
  intro i
  have h := endpoint_remainder (M := D * (ρ i/s)^3) hd (by linarith) (hg i)
    (fun t ht => h6 i t ⟨by linarith [ht.1], ht.2⟩)
  exact h.trans (le_of_eq (by ring))

/-- Final pointwise estimate, ready to integrate in s. -/
theorem pointwise_heat {g : ι → ℝ → ℝ} {ρ : ι → ℝ} {s m δ k J C D : ℝ}
    (hs : 0 < s) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hρ : ∀ i, ρ i ≤ m) (hδ : ∑ i, ρ i^2 = δ)
    (hmass : ∀ i, (∫ t in (0:ℝ)..1, g i t) = 1)
    (hj : ∑ i, -deriv (g i) 1 = J)
    (hl : ∑ i, (1 - g i 1) = k - s * J)
    (hg : ∀ i, ContDiff ℝ 6 (g i))
    (hD : 0 ≤ D)
    (h6 : ∀ i, ∀ t ∈ Icc (1/2:ℝ) 1, |iteratedDeriv 6 (g i) t| ≤ D * (ρ i/s)^3)
    (hC : 0 ≤ C) (ha : Marginal g ρ s m δ C) :
    |J - k / (s + 1/3) + δ / (15 * (s + 1/3)^3)| ≤
      (6 * (C * normConst) + 3 * (D/45)) * Real.sqrt m * δ / envelope s := by
  have hd := width_pos hs
  have hd' := width_le s
  have he := endpoint_sum hs hD hρ hδ hg h6 hd hd'
  rw [endlinear g hmass hj hl] at he
  have h := heat_error hs hd he (marginal_test hs hC hδ ha hd (by linarith))
  have hδ' : 0 ≤ δ := hδ ▸ Finset.sum_nonneg (fun i _ => sq_nonneg (ρ i))
  exact h.trans (scale_error hs hm hm' hδ' (mul_nonneg hC normConst_nonneg) (by positivity))

/-! A direct proof of the local sixth derivative estimate.

A positive Gaussian mixture of inverse standard deviation a is an integral
of exp(-(a*t+u)^2/2) against a finite positive measure on offsets u. Split
the squared Euclidean norm in the original Gaussian weight into parallel
and orthogonal components to obtain this form. Instead of doubling the
variance, dominate each differentiated Gaussian by two translates.
Choose the translations so both evaluation points stay outside (-1/4,1/4).
-/

def bell (x : ℝ) := Real.exp (-(x^2)/2)

lemma bell_pos (x : ℝ) : 0 < bell x := Real.exp_pos _

lemma bell_le_one (x : ℝ) : bell x ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])

lemma bell_smooth : ContDiff ℝ ∞ bell := by unfold bell; fun_prop

lemma bell_deriv (x : ℝ) : HasDerivAt bell (-x * bell x) x := by
  have h := ((((hasDerivAt_id' x).pow 2).neg).div_const 2).exp
  convert h using 1
  · rfl
  · simp [bell]
    ring

lemma bell_polynomial (n : ℕ) :
    ∃ q : Polynomial ℝ, iteratedDeriv n bell = fun x => q.eval x * bell x := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨q.derivative - Polynomial.X * q, ?_⟩
    rw [iteratedDeriv_succ, hq]
    funext x
    have h : deriv (fun y => q.eval y * bell y) x =
        q.derivative.eval x * bell x + q.eval x * (-x * bell x) :=
      ((q.hasDerivAt x).mul (bell_deriv x)).deriv
    rw [h]
    simp
    ring

lemma polynomial_exp_bound (q : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |q.eval x| ≤ C * Real.exp (|x|/4) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A,hA,hp⟩ := hp
    obtain ⟨B,hB,hq⟩ := hq
    refine ⟨A+B, by positivity, fun x => ?_⟩
    rw [Polynomial.eval_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hp x) (hq x))
  | monomial n c =>
    refine ⟨|c| * (4:ℝ)^n * n.factorial, by positivity, fun x => ?_⟩
    have h := Real.pow_div_factorial_le_exp _ (show 0 ≤ |x|/4 by positivity) n
    have hn : (0:ℝ) < n.factorial := by positivity
    rw [div_le_iff₀ hn, div_pow, div_le_iff₀ (by positivity)] at h
    rw [Polynomial.eval_monomial, abs_mul, abs_pow]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg c)).trans_eq (by ring)

theorem bell_shift (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x h : ℝ), 1/4 ≤ h → h ≤ 2 →
    |iteratedDeriv n bell x| ≤ C * (bell (x-h) + bell (x+h)) := by
  obtain ⟨q,hq⟩ := bell_polynomial n
  obtain ⟨C,hC,hp⟩ := polynomial_exp_bound q
  refine ⟨C * Real.exp 2, by positivity, fun x h hh hh' => ?_⟩
  rw [hq, abs_mul, abs_of_pos (bell_pos x)]
  refine (mul_le_mul_of_nonneg_right (hp x) (bell_pos x).le).trans ?_
  rw [mul_assoc, mul_assoc C (Real.exp 2)]
  apply mul_le_mul_of_nonneg_left _ hC
  have hh2 : h^2 ≤ 4 := by nlinarith
  rcases le_total 0 x with hx | hx
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (bell_pos (x+h)).le) (Real.exp_pos 2).le)
    rw [bell, bell, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, abs_of_nonneg hx]
    nlinarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (bell_pos (x-h)).le) (Real.exp_pos 2).le)
    rw [bell, bell, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, abs_of_nonpos hx]
    nlinarith

def shiftConst (n : ℕ) := (bell_shift n).choose

lemma shiftConst_nonneg (n : ℕ) : 0 ≤ shiftConst n := (bell_shift n).choose_spec.1

lemma bell_uniform (n : ℕ) (x : ℝ) : |iteratedDeriv n bell x| ≤ shiftConst n * 2 := by
  refine ((bell_shift n).choose_spec.2 x 1 (by norm_num) (by norm_num)).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith [bell_le_one (x-1), bell_le_one (x+1)])
    (shiftConst_nonneg n)

def component (a : ℝ) (n : ℕ) (t u : ℝ) :=
  a^n * iteratedDeriv n bell (a*t+u)

lemma component_bound (a : ℝ) (n : ℕ) (t u : ℝ) :
    ‖component a n t u‖ ≤ |a^n| * (shiftConst n * 2) := by
  rw [Real.norm_eq_abs, component, abs_mul]
  exact mul_le_mul_of_nonneg_left (bell_uniform _ _) (abs_nonneg _)

lemma component_cont (a : ℝ) (n : ℕ) (t : ℝ) : Continuous (component a n t) := by
  have h := (smooth_iter bell_smooth n).continuous
  unfold component
  fun_prop

lemma component_deriv (a : ℝ) (n : ℕ) (t u : ℝ) :
    HasDerivAt (fun x => component a n x u) (component a (n+1) t u) t := by
  have h := (bell_smooth.differentiable_iteratedDeriv n (by simp) (a*t+u)).hasDerivAt
  have h' := (h.comp t (((hasDerivAt_id' t).const_mul a).add_const u)).const_mul (a^n)
  unfold component
  rw [iteratedDeriv_succ, pow_succ]
  convert h' using 1 <;> first | rfl | ring

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

def mixture (a t : ℝ) := ∫ u, bell (a*t+u) ∂μ

lemma component_int (a : ℝ) (n : ℕ) (t : ℝ) : Integrable (component a n t) μ :=
  (integrable_const (|a^n| * (shiftConst n * 2))).mono'
    (component_cont a n t).aestronglyMeasurable (ae_of_all μ (component_bound a n t))

lemma mixture_deriv (a : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x => ∫ u, component a n x u ∂μ) (∫ u, component a (n+1) t u ∂μ) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := component a n) (F' := component a (n+1))
    (bound := fun _ => |a^(n+1)| * (shiftConst (n+1) * 2))
    (s := univ) univ_mem (Eventually.of_forall (fun x =>
      (component_cont a n x).aestronglyMeasurable)) (component_int μ a n t)
    (component_cont a (n+1) t).aestronglyMeasurable
    (ae_of_all μ (fun u x _ => component_bound a (n+1) x u)) (integrable_const _)
    (ae_of_all μ (fun u x _ => component_deriv a n x u))).2

theorem mixture_iter (a : ℝ) (n : ℕ) :
    iteratedDeriv n (mixture μ a) = fun t => ∫ u, component a n t u ∂μ := by
  induction n with
  | zero => funext t; simp [mixture, component]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    exact (mixture_deriv μ a n t).deriv

theorem mixture_smooth (a : ℝ) : ContDiff ℝ ∞ (mixture μ a) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [mixture_iter]
  exact fun t => (mixture_deriv μ a n t).differentiableAt

omit [IsFiniteMeasure μ] in
lemma mixture_nonneg (a t : ℝ) : 0 ≤ mixture μ a t :=
  integral_nonneg (fun _ => (bell_pos _).le)

lemma bell_int (a t : ℝ) : Integrable (fun u => bell (a*t+u)) μ := by
  have h := component_int μ a 0 t
  unfold component at h
  simpa only [pow_zero, one_mul, iteratedDeriv_zero] using h

theorem mixture_shift {a : ℝ} (ha : 0 < a) (t : ℝ) {h : ℝ} (hh : 1/4 ≤ h) (hh' : h ≤ 2) :
    |iteratedDeriv 6 (mixture μ a) t| ≤ a^6 * shiftConst 6 *
      (mixture μ a (t-h/a) + mixture μ a (t+h/a)) := by
  rw [mixture_iter, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h₁ := bell_int μ a (t-h/a)
  have h₂ := bell_int μ a (t+h/a)
  unfold mixture
  rw [← integral_add h₁ h₂, ← integral_const_mul]
  refine integral_mono (component_int μ a 6 t).norm
    ((h₁.add h₂).const_mul _) (fun u => ?_)
  simp only [Real.norm_eq_abs, component, abs_mul,
    abs_of_pos (show 0 < a^6 by positivity)]
  rw [show a * (t-h/a) + u = a*t + u - h by field_simp; ring,
    show a * (t+h/a) + u = a*t + u + h by field_simp; ring, mul_assoc (a^6)]
  exact mul_le_mul_of_nonneg_left ((bell_shift 6).choose_spec.2 _ h hh hh') (by positivity)

omit [IsFiniteMeasure μ] in
lemma profile_le_four {g : ℝ → ℝ} (hc : Continuous g) (he : Function.Even g)
    (hn : ∀ x, 0 ≤ g x) (hm : AntitoneOn g (Ici 0))
    (h₁ : (∫ x in (0:ℝ)..1, g x) = 1) {t : ℝ} (ht : 1/4 ≤ |t|) : g t ≤ 4 := by
  have heq : g |t| = g t := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, he t]
  have hlow : (∫ _ in (0:ℝ)..1/4, g |t|) ≤ ∫ x in (0:ℝ)..1/4, g x :=
    intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hc.intervalIntegrable _ _) (fun x hx => hm hx.1 (abs_nonneg _) (hx.2.trans ht))
  have hhigh : (∫ x in (0:ℝ)..1/4, g x) ≤ ∫ x in (0:ℝ)..1, g x :=
    intervalIntegral.integral_mono_interval le_rfl (by norm_num) (by norm_num)
      (ae_of_all _ hn) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const, heq, smul_eq_mul] at hlow
  linarith

/-- A fixed universal constant for all positive smoothing times and all columns. -/
def sixthConst := 8 * shiftConst 6

lemma sixthConst_nonneg : 0 ≤ sixthConst := mul_nonneg (by norm_num) (shiftConst_nonneg _)

theorem sixth_local {a t : ℝ} (ha : 0 ≤ a)
    (he : Function.Even (mixture μ a)) (hm : AntitoneOn (mixture μ a) (Ici 0))
    (h₁ : (∫ x in (0:ℝ)..1, mixture μ a x) = 1) (ht : t ∈ Icc (1/2:ℝ) 1) :
    |iteratedDeriv 6 (mixture μ a) t| ≤ sixthConst * (a^2)^3 := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [mixture_iter]
    simp [component]
  have hp := @profile_le_four (mixture μ a) (mixture_smooth μ a).continuous he
    (mixture_nonneg μ a) hm h₁
  have hshift : ∃ h : ℝ, 1/4 ≤ h ∧ h ≤ 2 ∧ 1/4 ≤ |t-h/a| := by
    rcases le_total 1 a with h | h
    · refine ⟨1/4, le_rfl, by norm_num, le_trans ?_ (le_abs_self _)⟩
      linarith [ht.1, div_le_self (by norm_num : (0:ℝ) ≤ 1/4) h]
    · refine ⟨2, by norm_num, le_rfl, le_trans ?_ (neg_le_abs _)⟩
      have h2 : 2 ≤ 2/a := (le_div_iff₀ ha).mpr (by linarith)
      linarith [ht.2]
  obtain ⟨h,hh,hh',hminus⟩ := hshift
  have hplus : 1/4 ≤ |t+h/a| :=
    le_trans (by linarith [ht.1, div_nonneg (show 0 ≤ h by linarith) ha.le]) (le_abs_self _)
  refine (mixture_shift μ ha t hh hh').trans ?_
  have hC := shiftConst_nonneg 6
  calc
    _ ≤ a^6 * shiftConst 6 * (4+4) :=
      mul_le_mul_of_nonneg_left (add_le_add (hp hminus) (hp hplus)) (by positivity)
    _ = _ := by unfold sixthConst; ring

/-- A finite measure mixes translates at scale √r. For r ≥ 0 the parameter
r describes inverse variance. The definition uses scale zero for r < 0. -/
def IsMixture (g : ℝ → ℝ) (r : ℝ) : Prop :=
  ∃ ν : FiniteMeasure ℝ, g = mixture ν (Real.sqrt r)

theorem IsMixture.smooth {g : ℝ → ℝ} {r : ℝ} (h : IsMixture g r) : ContDiff ℝ ∞ g := by
  obtain ⟨ν, rfl⟩ := h
  exact mixture_smooth _ _

theorem IsMixture.sixth {g : ℝ → ℝ} {r : ℝ} (h : IsMixture g r) (hr : 0 ≤ r)
    (he : Function.Even g) (hm : AntitoneOn g (Ici 0)) (h₁ : (∫ x in (0:ℝ)..1, g x) = 1)
    {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) 1) :
    |iteratedDeriv 6 g t| ≤ sixthConst * r^3 := by
  obtain ⟨ν, rfl⟩ := h
  simpa only [Real.sq_sqrt hr] using sixth_local ν (Real.sqrt_nonneg r) he hm h₁ ht

theorem IsMixture.approx {g : ℝ → ℝ} {r d : ℝ} (h : IsMixture g r) (hr : 0 ≤ r)
    (he : Function.Even g) (hm : AntitoneOn g (Ici 0)) (h₁ : (∫ x in (0:ℝ)..1, g x) = 1)
    (hd : 0 < d) (hd' : d ≤ 1/2) :
    |pair (test d) g - L g| ≤ d^5 * (sixthConst * r^3) / 45 :=
  endpoint_remainder hd (by linarith) (h.smooth.of_le (by simp))
    (fun _ ht => h.sixth hr he hm h₁ ⟨by linarith [ht.1], ht.2⟩)

def heatConst (C : ℝ) := 6 * (C * normConst) + 3 * (sixthConst/45)

lemma heatConst_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ heatConst C := by
  have := normConst_nonneg
  have := sixthConst_nonneg
  unfold heatConst
  positivity

/-- §7 from the two heat sums and the common-test marginal inequality.
The analytic profile inputs concern shape and normalization only. -/
theorem pointwise_heat_of_profiles {g : ι → ℝ → ℝ} {ρ : ι → ℝ} {s m δ k J C : ℝ}
    (hs : 0 < s) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hρ₀ : ∀ i, 0 ≤ ρ i) (hρ : ∀ i, ρ i ≤ m) (hδ : ∑ i, ρ i^2 = δ)
    (hmass : ∀ i, (∫ t in (0:ℝ)..1, g i t) = 1)
    (hj : ∑ i, -deriv (g i) 1 = J)
    (hl : ∑ i, (1 - g i 1) = k - s * J)
    (hrep : ∀ i, IsMixture (g i) (ρ i/s))
    (he : ∀ i, Function.Even (g i)) (hmono : ∀ i, AntitoneOn (g i) (Ici 0))
    (hC : 0 ≤ C) (ha : Marginal g ρ s m δ C) :
    |J - k / (s + 1/3) + δ / (15 * (s + 1/3)^3)| ≤
      heatConst C * (Real.sqrt m * δ) / envelope s := by
  rw [← mul_assoc]
  exact pointwise_heat hs hm hm' hρ hδ hmass hj hl
    (fun i => (hrep i).smooth.of_le (by simp)) sixthConst_nonneg
    (fun i _ ht => (hrep i).sixth (div_nonneg (hρ₀ i) hs.le) (he i) (hmono i) (hmass i) ht)
    hC ha

section LineProfile

open scoped RealInnerProductSpace ENNReal

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def offset (v : E) (s : ℝ) (z : E) : ℝ :=
  ⟪v,z⟫ / (s * Real.sqrt (‖v‖^2/s))

def transverse (v : E) (s : ℝ) (z : E) : ℝ :=
  Real.exp ((offset v s z)^2/2 - ‖z‖^2/(2*s))

lemma factor_weight (v z : E) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    Real.exp (-‖t • v + z‖^2/(2*s)) =
      transverse v s z * bell (Real.sqrt (‖v‖^2/s)*t + offset v s z) := by
  have ha := Real.sq_sqrt (show 0 ≤ ‖v‖^2/s by positivity)
  have hb : Real.sqrt (‖v‖^2/s) * offset v s z = ⟪v,z⟫/s := by
    by_cases hv : v = 0
    · simp [hv]
    have hvp := norm_pos_iff.mpr hv
    unfold offset
    field_simp
  rw [transverse, bell, ← Real.exp_add, norm_add_sq_real, real_inner_smul_left,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  congr 1
  linear_combination (norm := (field_simp; ring)) t^2/2 * ha + t * hb

lemma transverse_le (v z : E) {s : ℝ} (hs : 0 < s) : transverse v s z ≤ 1 := by
  by_cases hv : v = 0
  · simp only [transverse, offset, hv, inner_zero_left, zero_div, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_sub]
    exact Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))
  have hvp := norm_pos_iff.mpr hv
  have h := real_inner_mul_inner_self_le v z
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← sq] at h
  rw [transverse, Real.exp_le_one_iff, sub_nonpos, offset, div_pow, mul_pow,
    Real.sq_sqrt (by positivity)]
  field_simp
  nlinarith

/-- Restriction of a Gaussian average to a line, with any nonnegative
normalization. The direction may be zero. -/
theorem isMixture_line [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν : Measure X) [IsFiniteMeasure ν] (v : E) {z : X → E} (hz : Measurable z)
    {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c) :
    IsMixture (fun t => c * ∫ x, Real.exp (-‖t • v + z x‖^2/(2*s)) ∂ν) (‖v‖^2/s) := by
  let u := fun x => offset v s (z x)
  let f := fun x => ENNReal.ofReal (c * transverse v s (z x))
  have hu : Measurable u := by unfold u offset; fun_prop
  have hf : Measurable f := by unfold f transverse offset; fun_prop
  have hb : (∫⁻ x, f x ∂ν) ≤ ∫⁻ _ : X, ENNReal.ofReal c ∂ν := by
    apply lintegral_mono
    intro x
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hc (transverse_le v (z x) hs))
  have hfin : (∫⁻ x, f x ∂ν) ≠ ⊤ := by
    rw [lintegral_const] at hb
    exact (lt_of_le_of_lt hb (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (measure_lt_top ν univ))).ne
  let : IsFiniteMeasure (ν.withDensity f) := isFiniteMeasure_withDensity hfin
  refine ⟨⟨(ν.withDensity f).map u, inferInstance⟩, ?_⟩
  funext t
  change _ = ∫ y, bell (Real.sqrt (‖v‖^2/s)*t + y) ∂(ν.withDensity f).map u
  have hbell : Continuous (fun y => bell (Real.sqrt (‖v‖^2/s)*t + y)) :=
    bell_smooth.continuous.comp (by fun_prop : Continuous (fun y => Real.sqrt (‖v‖^2/s)*t + y))
  rw [integral_map hu.aemeasurable hbell.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hf (ae_of_all ν (fun _ => ENNReal.ofReal_lt_top)),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all ν fun x => ?_)
  have hx : 0 ≤ c * transverse v s (z x) := mul_nonneg hc (Real.exp_pos _).le
  simp only [f, u, ENNReal.toReal_ofReal hx, smul_eq_mul, factor_weight v (z x) hs, mul_assoc]

end LineProfile

/-! §7 only. Integrate the two-sided remainder using comparison of
primitives. This needs the differential heat identity and the boundary
values, with no separate measurability or integrability assumption on J. -/

lemma primitive_control {F B f b : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hF : ContinuousOn F (Icc x y)) (hB : ContinuousOn B (Icc x y))
    (hf : ∀ t ∈ Ioo x y, HasDerivAt F (f t) t)
    (hb : ∀ t ∈ Ioo x y, HasDerivAt B (b t) t)
    (h : ∀ t ∈ Ioo x y, |f t| ≤ b t) : |F y - F x| ≤ B y - B x := by
  have hp : MonotoneOn (B + F) (Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x y) (hB.add hF)
    · rw [interior_Icc]
      exact fun t ht => ((hb t ht).add (hf t ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [((hb t ht).add (hf t ht)).deriv]
      linarith [(abs_le.mp (h t ht)).1]
  have hn : MonotoneOn (B - F) (Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x y) (hB.sub hF)
    · rw [interior_Icc]
      exact fun t ht => ((hb t ht).sub (hf t ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [((hb t ht).sub (hf t ht)).deriv]
      linarith [(abs_le.mp (h t ht)).2]
  have hp' := hp (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  have hn' := hn (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  simp only [Pi.add_apply, Pi.sub_apply] at hp' hn'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma envelope_control {F f : ℝ → ℝ} {A : ℝ}
    (h₀ : ContinuousWithinAt F (Ici 0) 0)
    (hd : ∀ s : ℝ, 0 < s → HasDerivAt F (f s) s)
    (htop : Tendsto F atTop (𝓝 0))
    (hb : ∀ s : ℝ, 0 < s → |f s| ≤ A / envelope s) : |F 0| ≤ 5/2 * A := by
  have hc : ContinuousOn F (Ici 0) := by
    intro s hs
    rcases (show 0 ≤ s from hs).eq_or_lt with h|h
    · exact h ▸ h₀
    · exact (hd s h).continuousAt.continuousWithinAt
  have hhead : |F 1 - F 0| ≤ 2*A := by
    have h := primitive_control (B := fun s => 2*A*Real.sqrt s)
      (b := fun s => A/Real.sqrt s) (f := f) zero_le_one
      (hc.mono Icc_subset_Ici_self) (by fun_prop)
      (fun s hs => hd s hs.1)
      (fun s hs => by
        convert (Real.hasDerivAt_sqrt hs.1.ne').const_mul (2*A) using 1
        ring)
      (fun s hs => by simpa only [envelope, ite_eq_left hs.2.le] using hb s hs.1)
    simpa using h
  have htail (y : ℝ) (hy : 1 ≤ y) : |F y - F 1| ≤ -(A/2)/y^2 - (-(A/2)/1^2) := by
    apply primitive_control (F := F) (B := fun s => -(A/2)/s^2)
      (b := fun s => A/s^3) (f := f) hy
    · exact hc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr zero_le_one))
    · exact continuousOn_const.div (by fun_prop) fun s hs =>
        pow_ne_zero _ (zero_lt_one.trans_le hs.1).ne'
    · exact fun s hs => hd s (zero_lt_one.trans hs.1)
    · intro s hs
      have hs' := zero_lt_one.trans hs.1
      convert (hasDerivAt_const s (-(A/2))).div ((hasDerivAt_id' s).pow 2)
        (by dsimp; positivity) using 1
      simp only [Pi.pow_apply, Nat.cast_ofNat]
      field_simp
      ring
    · intro s hs
      simpa only [envelope, ite_eq_right (not_le.mpr hs.1)] using hb s (zero_lt_one.trans hs.1)
  have hout : |F 1| ≤ A/2 := by
    have hlim : Tendsto (fun s : ℝ => -(A/2)/s^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
    have h := le_of_tendsto_of_tendsto (htop.sub_const (F 1)).abs
      (hlim.sub_const (-(A/2)/1^2)) (eventually_atTop.2 ⟨1, htail⟩)
    simpa using h
  rw [abs_sub_comm] at hhead
  linarith only [hout, hhead, abs_sub_abs_le_abs_sub (F 0) (F 1)]

def leading (δ s : ℝ) : ℝ := (δ/30) / (s+1/3)^2

lemma leading_deriv (δ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (leading δ) (-(δ / (15*(s+1/3)^3))) s := by
  unfold leading
  convert (hasDerivAt_const s (δ/30)).div
    (((hasDerivAt_id' s).add_const (1/3)).pow 2) (by dsimp; positivity) using 1
  simp only [Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  ring

lemma leading_top (δ : ℝ) : Tendsto (leading δ) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_atTop_add_const_right _ _ tendsto_id))

/-- The expansion in §7 from the pointwise heat error. H(0) is the excess
log volume before adding the first correction. -/
theorem volume_of_pointwise {H J : ℝ → ℝ} {k δ A : ℝ}
    (h₀ : ContinuousWithinAt H (Ici 0) 0)
    (hd : ∀ s : ℝ, 0 < s → HasDerivAt H (k / (s + 1 / 3) - J s) s)
    (htop : Tendsto H atTop (𝓝 0))
    (hp : ∀ s : ℝ, 0 < s →
      |J s - k / (s + 1/3) + δ / (15 * (s + 1/3)^3)| ≤ A / envelope s) :
    |H 0 + 3/10 * δ| ≤ 5/2 * A := by
  have h := envelope_control (h₀.add (leading_deriv δ le_rfl).continuousAt.continuousWithinAt)
    (f := fun s => k / (s+1/3) - J s + -(δ/(15*(s+1/3)^3)))
    (A := A) (fun s hs => (hd s hs).add (leading_deriv δ hs.le))
    (by simpa only [add_zero, Pi.add_def] using htop.add (leading_top δ))
    (fun s hs => by
      rw [show k/(s+1/3) - J s + -(δ/(15*(s+1/3)^3)) =
        -(J s - k/(s+1/3) + δ/(15*(s+1/3)^3)) by ring, abs_neg]
      exact hp s hs)
  rw [show 3/10 * δ = leading δ 0 by unfold leading; ring]
  exact h

/-! Coordinate resampling on the Euclidean cube.

Swapping the i-th coordinate with one auxiliary uniform variable is an
isometry preserving the enlarged cube. This gives the profile formula
without choosing a numbering of the remaining coordinates. -/
section Resample

abbrev Vec (N : ℕ) := EuclideanSpace ℝ (Fin N)

variable {N k : ℕ}

def box (N : ℕ) : Set (Vec N) := {x | ∀ i, |x i| ≤ 1}

def put (i : Fin N) (x : Vec N) (t : ℝ) : Vec N :=
  WithLp.toLp 2 (fun j => if j = i then t else x j)

@[simp] lemma put_apply (i : Fin N) (x : Vec N) (t : ℝ) (j : Fin N) :
    put i x t j = if j = i then t else x j := rfl

lemma put_add (i : Fin N) (x y : Vec N) (t u : ℝ) :
    put i (x+y) (t+u) = put i x t + put i y u := by
  ext j
  by_cases h : j = i <;> simp [h]

lemma put_smul (i : Fin N) (x : Vec N) (t a : ℝ) :
    put i (a • x) (a*t) = a • put i x t := by
  ext j
  by_cases h : j = i <;> simp [h]

lemma put_decomp (i : Fin N) (x : Vec N) (t : ℝ) :
    put i x t = t • EuclideanSpace.single i (1:ℝ) + put i x 0 := by
  ext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

lemma put_norm (i : Fin N) (x : Vec N) (t : ℝ) :
    (x i)^2 + ‖put i x t‖^2 = t^2 + ‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j => x j ^ 2) (Finset.mem_univ i)]
  have h : ∑ j ∈ Finset.univ.erase i, (put i x t j)^2 =
      ∑ j ∈ Finset.univ.erase i, (x j)^2 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [Finset.ne_of_mem_erase hj]
  rw [h, put_apply, ite_eq_left rfl]
  ring

def exchange (i : Fin N) : WithLp 2 (ℝ × Vec N) →ₗᵢ[ℝ] WithLp 2 (ℝ × Vec N) where
  toFun p := WithLp.toLp 2 (p.snd i, put i p.snd p.fst)
  map_add' p q := by
    change WithLp.toLp 2 ((p.snd + q.snd) i, put i (p.snd + q.snd) (p.fst+q.fst)) =
      WithLp.toLp 2 (p.snd i + q.snd i, put i p.snd p.fst + put i q.snd q.fst)
    rw [put_add]
    rfl
  map_smul' a p := by
    change WithLp.toLp 2 ((a • p.snd) i, put i (a • p.snd) (a*p.fst)) =
      WithLp.toLp 2 (a * p.snd i, a • put i p.snd p.fst)
    rw [put_smul]
    rfl
  norm_map' p := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    exact put_norm i p.snd p.fst

def exchEquiv (i : Fin N) : (ℝ × Vec N) ≃ᵐ (ℝ × Vec N) :=
  (MeasurableEquiv.toLp 2 _).trans (((exchange i).toLinearIsometryEquiv rfl).toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 _).symm)

lemma exchange_apply (i : Fin N) (p : ℝ × Vec N) :
    exchEquiv i p = (p.2 i, put i p.2 p.1) := rfl

lemma exchange_volume (i : Fin N) : MeasurePreserving (exchEquiv i) volume volume :=
  (WithLp.volume_preserving_ofLp ℝ (Vec N)).comp
    (((exchange i).toLinearIsometryEquiv rfl).measurePreserving.comp
      (WithLp.volume_preserving_toLp ℝ (Vec N)))

lemma exchange_box (i : Fin N) :
    (exchEquiv i) ⁻¹' (Icc (-1:ℝ) 1 ×ˢ box N) = Icc (-1:ℝ) 1 ×ˢ box N := by
  ext p
  simp only [mem_preimage, exchange_apply, mem_prod, box, mem_ofPred_eq, mem_Icc, ← abs_le]
  constructor
  · rintro ⟨hi,h⟩
    refine ⟨by simpa using h i, fun j => ?_⟩
    by_cases hj : j = i
    · exact hj ▸ hi
    · simpa [hj] using h j
  · rintro ⟨ht,h⟩
    refine ⟨h i, fun j => ?_⟩
    rw [put_apply]
    split
    · exact ht
    · exact h j

lemma put_cont (i : Fin N) : Continuous (fun p : ℝ × Vec N => put i p.2 p.1) := by
  have h : Continuous (fun p : ℝ × Vec N => exchEquiv i p) :=
    (WithLp.linearEquiv 2 ℝ (ℝ × Vec N)).toLinearMap.continuous_of_finiteDimensional.comp
      ((exchange i).continuous.comp
        (WithLp.linearEquiv 2 ℝ (ℝ × Vec N)).symm.toLinearMap.continuous_of_finiteDimensional)
  exact h.snd

lemma box_compact (N : ℕ) : IsCompact (box N) := by
  have h : box N = WithLp.toLp 2 '' Icc (fun _ : Fin N => (-1:ℝ)) (fun _ => 1) := by
    ext x
    constructor
    · intro hx
      exact ⟨x.ofLp, ⟨fun i => (abs_le.mp (hx i)).1, fun i => (abs_le.mp (hx i)).2⟩, rfl⟩
    · rintro ⟨x,hx,rfl⟩ i
      exact abs_le.mpr ⟨hx.1 i, hx.2 i⟩
  rw [h]
  exact isCompact_Icc.image
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap.continuous_of_finiteDimensional

/-- Replacing one coordinate by an independent uniform variable preserves
the cube integral, including its original volume factor. -/
theorem resample (i : Fin N) {F : Vec N → ℝ} (hF : ContinuousOn F (box N)) :
    mean (fun t => ∫ x in box N, F (put i x t)) = ∫ x in box N, F x := by
  let S := Icc (-1:ℝ) 1 ×ˢ box N
  have hK : IsCompact S := isCompact_Icc.prod (box_compact _)
  have h₁ : ContinuousOn (fun p : ℝ × Vec N => F (put i p.2 p.1)) S :=
    hF.comp (put_cont i).continuousOn (by
      intro p hp
      have hx : p ∈ (exchEquiv i) ⁻¹' S := by
        rw [show (exchEquiv i) ⁻¹' S = S from exchange_box i]
        exact hp
      exact hx.2)
  have h₂ : ContinuousOn (fun p : ℝ × Vec N => F p.2) S :=
    hF.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have h := (exchange_volume i).setIntegral_preimage_emb (exchEquiv i).measurableEmbedding
    (fun p => F p.2) S
  rw [show (exchEquiv i) ⁻¹' S = S from exchange_box i] at h
  change (∫ p in S, F (put i p.2 p.1)) = ∫ p in S, F p.2 at h
  unfold S at h h₁ h₂ hK
  rw [Measure.volume_eq_prod, setIntegral_prod _ (h₁.integrableOn_compact hK),
    setIntegral_prod _ (h₂.integrableOn_compact hK)] at h
  dsimp only at h
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1), smul_eq_mul] at h
  unfold mean
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc, h]
  ring

variable (A : Vec N →ₗ[ℝ] Vec k) (s : ℝ)

def col (i : Fin N) := A (EuclideanSpace.single i 1)

def weight (x : Vec N) := Real.exp (-‖A x‖^2/(2*s))

def mass := ∫ x in box N, weight A s x

/-- Integrating over the replaced coordinate contributes the same factor of
two to the numerator as in the absolute-value density. -/
def profile (i : Fin N) (t : ℝ) := (∫ x in box N, weight A s (put i x t)) / mass A s

lemma weight_cont : Continuous (weight A s) := by
  have hA := A.continuous_of_finiteDimensional
  unfold weight
  fun_prop

lemma mass_positive : 0 < mass A s := by
  have hK : box N ∈ 𝓝 (0 : Vec N) := by
    apply Filter.mem_of_superset (Metric.ball_mem_nhds _ zero_lt_one)
    intro x hx i
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact (show |x i| ≤ ‖x‖ from by
      simpa using (PiLp.norm_apply_le x i)).trans hx.le
  have : NeZero (volume (box N)) := ⟨(volume.measure_pos_of_mem_nhds hK).ne'⟩
  unfold mass weight
  apply integral_exp_pos
  exact (weight_cont A s).continuousOn.integrableOn_compact (box_compact _)

lemma profile_even (i : Fin N) : Function.Even (profile A s i) := by
  intro t
  have h := (Measure.measurePreserving_neg (volume : Measure (Vec N))).setIntegral_preimage_emb
    (MeasurableEquiv.neg _).measurableEmbedding (fun x => weight A s (put i x (-t))) (box N)
  have hneg : Neg.neg ⁻¹' (box N) = box N := by
    ext x
    simp [box]
  have hn (x : Vec N) : put i (-x) (-t) = -put i x t := by
    ext j
    by_cases h : j = i <;> simp [h]
  rw [hneg] at h
  unfold profile
  rw [← h]
  simp only [hn, weight, map_neg, norm_neg]

lemma profile_isMixture (i : Fin N) (hs : 0 < s) :
    IsMixture (profile A s i) (‖col A i‖^2/s) := by
  let : IsFiniteMeasure ((volume : Measure (Vec N)).restrict (box N)) :=
    isFiniteMeasure_restrict.mpr (box_compact _).measure_lt_top.ne
  have hz : Continuous (fun x : Vec N => A (put i x 0)) :=
    A.continuous_of_finiteDimensional.comp ((put_cont i).comp
      (by fun_prop : Continuous (fun x : Vec N => ((0:ℝ), x))))
  have h := isMixture_line (volume.restrict (box N)) (col A i) hz.measurable hs
    (inv_nonneg.mpr (mass_positive A s).le)
  have he : profile A s i = (fun t => (mass A s)⁻¹ *
      ∫ x in box N, Real.exp (-‖t • col A i + A (put i x 0)‖^2/(2*s))) := by
    funext t
    rw [profile, div_eq_inv_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    simp only [weight, put_decomp i x t, map_add, map_smul, col]
  rw [he]
  exact h

lemma profile_norm (i : Fin N) (hs : 0 < s) :
    (∫ t in (0:ℝ)..1, profile A s i t) = 1 := by
  rw [← mean_even (profile_isMixture A s i hs).smooth.continuous (profile_even A s i)]
  have h := resample i (weight_cont A s).continuousOn
  change mean (fun t => ∫ x in box N, weight A s (put i x t)) = mass A s at h
  unfold mean at h ⊢
  simp only [profile, intervalIntegral.integral_div]
  rw [div_right_comm, h, div_self (mass_positive A s).ne']

lemma mean_even_on {f : ℝ → ℝ} (hc : ContinuousOn f (Icc (-1:ℝ) 1))
    (he : ∀ t ∈ Icc (-1:ℝ) 1, f (-t) = f t) :
    mean f = ∫ t in (0:ℝ)..1, f t := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := 1) f
  rw [neg_zero] at h
  have h' : (∫ x in (0:ℝ)..1, f (-x)) = ∫ x in (0:ℝ)..1, f x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    exact he x ⟨by linarith [hx.1], hx.2⟩
  unfold mean
  have h₁ : IntervalIntegrable f volume (-1) 0 :=
    ContinuousOn.intervalIntegrable (hc.mono (by
      rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)]
      exact Icc_subset_Icc_right zero_le_one))
  have h₂ : IntervalIntegrable f volume 0 1 :=
    ContinuousOn.intervalIntegrable (hc.mono (by
      rw [uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_left (by norm_num)))
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, ← h, h']
  ring

/-- The formula for a one-coordinate observable in the positive-time law. -/
def tilted (i : Fin N) (p : ℝ → ℝ) :=
  (∫ x in box N, weight A s x * p (x i)) / mass A s

lemma tilted_mean (i : Fin N) {p : ℝ → ℝ} (hp : ContinuousOn p (Icc (-1:ℝ) 1)) :
    tilted A s i p = mean (fun t => p t * profile A s i t) := by
  have ht : ContinuousOn (fun x : Vec N => weight A s x * p (x i)) (box N) :=
    (weight_cont A s).continuousOn.mul
      (hp.comp (by fun_prop) (fun x hx => abs_le.mp (hx i)))
  have h := resample i ht
  simp only [put_apply, ite_true, integral_mul_const] at h
  unfold tilted
  rw [← h]
  unfold mean
  simp only [profile, ← mul_div_assoc, intervalIntegral.integral_div]
  rw [div_right_comm]
  congr 2
  apply intervalIntegral.integral_congr
  intro t _
  exact mul_comm _ _

theorem tilted_eq_pair (hs : 0 < s) (i : Fin N) (p : ℝ → ℝ) (hp : IsTest p) :
    tilted A s i p = pair p (profile A s i) := by
  rw [tilted_mean A s i hp.1.continuousOn]
  apply mean_even_on
  · exact hp.1.continuousOn.mul (profile_isMixture A s i hs).smooth.continuous.continuousOn
  · intro t ht
    rw [hp.2.1 t ht, profile_even A s i t]

lemma profile_smooth (i : Fin N) (hs : 0 < s) : ContDiff ℝ ∞ (profile A s i) :=
  (profile_isMixture A s i hs).smooth

lemma profile_nonneg (i : Fin N) (t : ℝ) : 0 ≤ profile A s i t :=
  div_nonneg (integral_nonneg (fun _ => (Real.exp_pos _).le)) (mass_positive A s).le

lemma profile_sixth (i : Fin N) (hs : 0 < s) (hm : AntitoneOn (profile A s i) (Ici 0))
    (t : ℝ) (ht : t ∈ Icc (1/2:ℝ) 1) :
    |iteratedDeriv 6 (profile A s i) t| ≤ sixthConst * (‖col A i‖^2/s)^3 :=
  (profile_isMixture A s i hs).sixth (by positivity)
    (profile_even A s i) hm (profile_norm A s i hs) ht

lemma profile_approx (i : Fin N) (hs : 0 < s) (hm : AntitoneOn (profile A s i) (Ici 0))
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2) :
    |tilted A s i (test d) - L (profile A s i)| ≤
      d^5 * (sixthConst * (‖col A i‖^2/s)^3) / 45 := by
  rw [tilted_eq_pair A s hs i _ (isTest hd (by linarith))]
  exact (profile_isMixture A s i hs).approx (by positivity)
    (profile_even A s i) hm (profile_norm A s i hs) hd hd'

/-- The family estimate from Defs at a single time, after unfolding the
positive-time branch of Section.tilted. -/
def TiltedMarginal (ρ : Fin N → ℝ) (m δ C : ℝ) : Prop :=
  ∀ p : Fin N → ℝ → ℝ, (∀ i, IsTest (p i)) →
    |(∑ i, tilted A s i (p i)) -
      9/(8*(1+3*s)^2) * ∑ i, ρ i^2 * mean (fun u => u^4 * p i u)| ≤
      C * (⨆ i, size (p i)) * (Real.sqrt m * δ) / (1+3*s)^(5/2:ℝ)

theorem pointwise_heat_of_tilted [Nonempty (Fin N)] {ρ : Fin N → ℝ} {m δ J C : ℝ}
    (hs : 0 < s) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hcol : ∀ i, ‖col A i‖^2 = ρ i) (hρ : ∀ i, ρ i ≤ m) (hδ : ∑ i, ρ i^2 = δ)
    (hj : ∑ i, -deriv (profile A s i) 1 = J)
    (hl : ∑ i, (1 - profile A s i 1) = (k:ℝ) - s * J)
    (hmono : ∀ i, AntitoneOn (profile A s i) (Ici 0))
    (hC : 0 ≤ C) (ha : TiltedMarginal A s ρ m δ C) :
    |J - (k:ℝ) / (s + 1/3) + δ / (15 * (s + 1/3)^3)| ≤
      heatConst C * (Real.sqrt m * δ) / envelope s := by
  refine pointwise_heat_of_profiles hs hm hm' (fun i => (sq_nonneg _).trans_eq (hcol i))
    hρ hδ (fun i => profile_norm A s i hs) hj hl ?_ (profile_even A s) hmono hC ?_
  · intro i
    rw [← hcol i]
    exact profile_isMixture A s i hs
  · exact marginal_of_family (tilted A s) (tilted_eq_pair A s hs) ha

def volumeConst (C : ℝ) := 5/2 * heatConst C

theorem volumeConst_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ volumeConst C :=
  mul_nonneg (by norm_num) (heatConst_nonneg hC)

/-- The §7 implication for an individual section. The constant depends
only on the constant in the marginal theorem. All profile tests, their
normalization and smoothness, and the sixth-order estimate are internal. -/
theorem volume_of_tilted [Nonempty (Fin N)] {ρ : Fin N → ℝ} {m δ V C : ℝ}
    {H J : ℝ → ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hcol : ∀ i, ‖col A i‖^2 = ρ i) (hρ : ∀ i, ρ i ≤ m) (hδ : ∑ i, ρ i^2 = δ)
    (h₀ : ContinuousWithinAt H (Ici 0) 0)
    (hV : H 0 = V - (k:ℝ) * Real.log (6/Real.pi))
    (hd : ∀ s : ℝ, 0 < s → HasDerivAt H ((k:ℝ) / (s + 1/3) - J s) s)
    (htop : Tendsto H atTop (𝓝 0))
    (hj : ∀ s : ℝ, 0 < s → ∑ i, -deriv (profile A s i) 1 = J s)
    (hl : ∀ s : ℝ, 0 < s → ∑ i, (1 - profile A s i 1) = (k:ℝ) - s * J s)
    (hmono : ∀ s : ℝ, 0 < s → ∀ i, AntitoneOn (profile A s i) (Ici 0))
    (hC : 0 ≤ C) (ha : ∀ s : ℝ, 0 < s → TiltedMarginal A s ρ m δ C) :
    |V - ((k:ℝ)*Real.log (6/Real.pi) - 3/10*δ)| ≤ volumeConst C * (Real.sqrt m * δ) := by
  have h := volume_of_pointwise h₀ hd htop (fun s hs =>
    pointwise_heat_of_tilted A s hs hm hm' hcol hρ hδ (hj s hs) (hl s hs)
      (hmono s hs) hC (ha s hs))
  rw [hV] at h
  rw [show V - ((k:ℝ)*Real.log (6/Real.pi) - 3/10*δ) =
      V - (k:ℝ)*Real.log (6/Real.pi) + 3/10*δ by ring, volumeConst, mul_assoc (5/2)]
  exact h

/-- Definitionally Section.tilted when A is the section's normal map and
zeroLaw is its section average. The proof only uses positive times. -/
def law (zeroLaw : (Vec N → ℝ) → ℝ) (r : ℝ) (f : Vec N → ℝ) : ℝ :=
  if r = 0 then zeroLaw f else (∫ x in box N, weight A r x * f x) / mass A r

theorem law_eq_tilted (zeroLaw : (Vec N → ℝ) → ℝ) (hs : 0 < s)
    (i : Fin N) (p : ℝ → ℝ) :
    law A zeroLaw s (fun x => p (x i)) = tilted A s i p :=
  ite_eq_right hs.ne'

theorem law_eq_pair (zeroLaw : (Vec N → ℝ) → ℝ) (hs : 0 < s)
    (i : Fin N) (p : ℝ → ℝ) (hp : IsTest p) :
    law A zeroLaw s (fun x => p (x i)) = pair p (profile A s i) :=
  (law_eq_tilted A s zeroLaw hs i p).trans (tilted_eq_pair A s hs i p hp)

/-- Exactly the test-family input in Defs after specializing to one section
and its bound on m. The zero-time branch is never invoked. -/
def LawMarginal (zeroLaw : (Vec N → ℝ) → ℝ) (ρ : Fin N → ℝ) (m δ C : ℝ) : Prop :=
  ∀ p : Fin N → ℝ → ℝ, (∀ i, IsTest (p i)) → ∀ r : ℝ, 0 ≤ r →
    |(∑ i, law A zeroLaw r (fun x => p i (x i))) -
      9/(8*(1+3*r)^2) * ∑ i, ρ i^2 * mean (fun u => u^4 * p i u)| ≤
      C * (⨆ i, size (p i)) * (Real.sqrt m * δ) / (1+3*r)^(5/2:ℝ)

lemma LawMarginal.positive {A : Vec N →ₗ[ℝ] Vec k}
    {zeroLaw : (Vec N → ℝ) → ℝ} {ρ : Fin N → ℝ} {m δ C : ℝ}
    (h : LawMarginal A zeroLaw ρ m δ C) (r : ℝ) (hr : 0 < r) :
    TiltedMarginal A r ρ m δ C := by
  intro p hp
  simpa only [law_eq_tilted A r zeroLaw hr] using h p hp r hr.le

/-- Direct application to the fixed-section instance of Defs.Marginal.
Use A = S.A.toEuclideanLin, zeroLaw = S.avg, H = S.heatH and J = S.heatJ. -/
theorem volume_of_marginal [Nonempty (Fin N)] (zeroLaw : (Vec N → ℝ) → ℝ)
    {ρ : Fin N → ℝ} {m δ V C : ℝ} {H J : ℝ → ℝ}
    (hm : m ≤ 1) (hcol : ∀ i, ‖col A i‖^2 = ρ i) (hρ : ∀ i, ρ i ≤ m)
    (hδ : ∑ i, ρ i^2 = δ)
    (h₀ : ContinuousWithinAt H (Ici 0) 0)
    (hV : H 0 = V - (k:ℝ) * Real.log (6/Real.pi))
    (hd : ∀ s : ℝ, 0 < s → HasDerivAt H ((k:ℝ) / (s + 1/3) - J s) s)
    (htop : Tendsto H atTop (𝓝 0))
    (hj : ∀ s : ℝ, 0 < s → ∑ i, -deriv (profile A s i) 1 = J s)
    (hl : ∀ s : ℝ, 0 < s → ∑ i, (1 - profile A s i 1) = (k:ℝ) - s * J s)
    (hmono : ∀ s : ℝ, 0 < s → ∀ i, AntitoneOn (profile A s i) (Ici 0))
    (hC : 0 ≤ C) (ha : LawMarginal A zeroLaw ρ m δ C) :
    |V - ((k:ℝ)*Real.log (6/Real.pi) - 3/10*δ)| ≤ volumeConst C * (Real.sqrt m * δ) := by
  obtain ⟨i⟩ := ‹Nonempty (Fin N)›
  have hm₀ := ((sq_nonneg _).trans_eq (hcol i)).trans (hρ i)
  exact volume_of_tilted A hm₀ hm hcol hρ hδ h₀ hV hd htop hj hl hmono hC ha.positive

end Resample

end CubeSections.Endpoint


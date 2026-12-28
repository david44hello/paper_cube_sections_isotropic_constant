-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeSections.Analysis

@[expose] public section

noncomputable section

namespace CubeSections.Spectrum

/-!
# Finite spectral estimates for §8

The entries of `lam` are eigenvalues of C on H, repeated according to multiplicity.
All spectra are indexed by finsets, so zero-dimensional subspaces require no exceptions.
The logarithmic correction is expanded at 3λ = 1.

* `good_loss_scaled` proves (det-rem) using a diagonal approximation.
* `neg_log_prod_scaled_of_moments` needs only the middle second moment, a fourth
  moment up to λ = 1, large-eigenvalue mass and a bound for the missing determinant.
* `neg_log_prod_all_moments` uses global moments when available.

In determinant estimates B denotes an upper bound for the negative log of the
small scaled determinant minus the number of small eigenvalues.
-/

open Finset Real Set

/-- Taylor estimate on the whole half-line x ≤ 1/2. The derivative of the
remainder is -x^n/(1-x), even outside the radius of convergence of the series. -/
theorem log_taylor_half {x : ℝ} (hx : x ≤ 1 / 2) (n : ℕ) :
    |(∑ i ∈ range n, x ^ (i + 1) / (i + 1)) + log (1 - x)| ≤ 2 * |x| ^ (n + 1) := by
  let F (y : ℝ) := (∑ i ∈ range n, y ^ (i + 1) / (i + 1)) + log (1 - y)
  let D (y : ℝ) := -(y ^ n) / (1 - y)
  let I := Icc (-|x|) (min |x| (1 / 2))
  have derivF (y : ℝ) (hy : y ∈ I) : HasDerivAt F (D y) y := by
    have h : y < 1 := lt_of_le_of_lt (le_trans hy.2 (min_le_right _ _)) (by norm_num)
    have hd : HasDerivAt F
        ((∑ i ∈ range n, ↑(i + 1) * y ^ i / ((i : ℝ) + 1)) + (-1) / (1 - y)) y :=
      .add (.fun_sum fun i _ ↦ (hasDerivAt_pow (i + 1) y).div_const ((i : ℝ) + 1))
        (((hasDerivAt_id y).const_sub _).log (sub_ne_zero.2 h.ne'))
    convert hd using 1
    calc
      D y = (∑ i ∈ range n, y ^ i) + -1 / (1 - y) := by
        rw [geom_sum_eq h.ne, show y - 1 = -(1 - y) by ring, div_neg]
        unfold D
        ring
      _ = _ := by
        congr with i
        rw [Nat.cast_succ, mul_div_cancel_left₀ _ (Nat.cast_add_one_pos i).ne']
  have bound (y : ℝ) (hy : y ∈ I) : |D y| ≤ 2 * |x| ^ n := by
    have ha : |y| ≤ |x| := abs_le.mpr ⟨hy.1, hy.2.trans (min_le_left _ _)⟩
    have hb : y ≤ 1 / 2 := hy.2.trans (min_le_right _ _)
    have hp : 0 < 1 - y := by linarith
    rw [show D y = -(y ^ n) / (1 - y) from rfl, abs_div, abs_neg, abs_pow,
      abs_of_pos hp, div_le_iff₀ hp]
    exact (pow_le_pow_left₀ (abs_nonneg _) ha n).trans (by
      nlinarith [mul_nonneg (show 0 ≤ 1 / 2 - y by linarith) (pow_nonneg (abs_nonneg x) n)])
  have h0 : (0 : ℝ) ∈ I := ⟨neg_nonpos.mpr (abs_nonneg _), le_min (abs_nonneg _) (by norm_num)⟩
  have h1 : x ∈ I := ⟨neg_abs_le _, le_min (le_abs_self _) hx⟩
  have h : ‖F x - F 0‖ ≤ 2 * |x| ^ n * ‖x - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy ↦ (derivF y hy).hasDerivWithinAt) bound (convex_Icc _ _) h0 h1
  simpa [F, pow_succ, mul_assoc] using h

/-- Quadratic approximation with a cubic error, including the endpoint 1/6. -/
theorem abs_log_quadratic {a : ℝ} (ha : 1 / 6 ≤ a) :
    |3 * a - 1 - log (3 * a) - (3 * a - 1) ^ 2 / 2| ≤ 2 * |3 * a - 1| ^ 3 := by
  have h := log_taylor_half (x := 1 - 3 * a) (by linarith) 2
  norm_num [sum_range_succ, abs_sub_comm (1 : ℝ) (3 * a)] at h
  rw [← abs_neg]
  convert h using 2
  ring

variable {ι : Type*}

/-- Cauchy–Schwarz interpolation, for any finite real family. -/
theorem sum_abs_cube_le (s : Finset ι) (x : ι → ℝ) :
    ∑ i ∈ s, |x i| ^ 3 ≤ √(∑ i ∈ s, x i ^ 2) * √(∑ i ∈ s, x i ^ 4) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => |x i|) (fun i => |x i| ^ 2)
  have hc (z : ℝ) : |z| * z ^ 2 = |z| ^ 3 := by
    rw [← sq_abs z]
    ring
  have hq (z : ℝ) : (z ^ 2) ^ 2 = z ^ 4 := by ring
  simpa only [hc, sq_abs, hq] using h

/-- Scalar loss after the linear part of the negative log determinant. -/
def loss (a : ℝ) : ℝ := 3 * a - 1 - log (3 * a)

/-- Centered moment of the scaled eigenvalues, without normalization. -/
def moment (s : Finset ι) (lam : ι → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ s, (3 * lam i - 1) ^ n

theorem loss_nonneg {a : ℝ} (ha : 0 < a) : 0 ≤ loss a :=
  sub_nonneg.mpr (log_le_sub_one_of_pos (by positivity))

theorem loss_le_of_large {a : ℝ} (ha : 1 < a) : loss a ≤ 3 * a := by
  unfold loss
  linarith [log_nonneg (show 1 ≤ 3 * a by linarith)]

theorem taylor_sum_le {s : Finset ι} {lam : ι → ℝ} (hl : ∀ i ∈ s, 1 / 6 ≤ lam i) :
    |(∑ i ∈ s, loss (lam i)) - moment s lam 2 / 2| ≤
      2 * ∑ i ∈ s, |3 * lam i - 1| ^ 3 := by
  rw [moment, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi => abs_log_quadratic (hl i hi))

/-- Moment form of the Taylor bound, with no upper cutoff. -/
theorem taylor_sum_moments {s : Finset ι} {lam : ι → ℝ} (hl : ∀ i ∈ s, 1 / 6 ≤ lam i) :
    |(∑ i ∈ s, loss (lam i)) - moment s lam 2 / 2| ≤
      2 * (√(moment s lam 2) * √(moment s lam 4)) :=
  (taylor_sum_le hl).trans (mul_le_mul_of_nonneg_left
    (sum_abs_cube_le s fun i => 3 * lam i - 1) (by norm_num))

/-- Expansion through the signed cubic term, with fourth-order error. -/
theorem abs_log_cubic {a : ℝ} (ha : 1 / 6 ≤ a) :
    |loss a - (3 * a - 1) ^ 2 / 2 + (3 * a - 1) ^ 3 / 3| ≤ 2 * |3 * a - 1| ^ 4 := by
  have h := log_taylor_half (x := 1 - 3 * a) (by linarith) 3
  norm_num [sum_range_succ, abs_sub_comm (1 : ℝ) (3 * a)] at h
  unfold loss
  rw [← abs_neg]
  convert h using 2
  ring

theorem taylor_sum_cubic {s : Finset ι} {lam : ι → ℝ} (hl : ∀ i ∈ s, 1 / 6 ≤ lam i) :
    |(∑ i ∈ s, loss (lam i)) - moment s lam 2 / 2 + moment s lam 3 / 3| ≤
      2 * moment s lam 4 := by
  unfold moment
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  simpa only [← abs_pow, abs_of_nonneg (show 0 ≤ (3 * lam i - 1) ^ 4 by positivity)] using
    abs_log_cubic (hl i hi)

/-! ## Splitting at 1/6 and 1 -/

def small (s : Finset ι) (lam : ι → ℝ) := s.filter fun i => lam i < 1 / 6

def good (s : Finset ι) (lam : ι → ℝ) := s.filter fun i => 1 / 6 ≤ lam i

def middle (s : Finset ι) (lam : ι → ℝ) := (good s lam).filter fun i => lam i ≤ 1

def large (s : Finset ι) (lam : ι → ℝ) := s.filter fun i => 1 < lam i

theorem sum_small_add_good (s : Finset ι) (lam f : ι → ℝ) :
    (∑ i ∈ small s lam, f i) + (∑ i ∈ good s lam, f i) = ∑ i ∈ s, f i := by
  simpa [small, good] using s.sum_filter_add_sum_filter_not (fun i => lam i < 1 / 6) f

theorem sum_middle_add_large (s : Finset ι) (lam f : ι → ℝ) :
    (∑ i ∈ middle s lam, f i) + (∑ i ∈ large s lam, f i) =
      ∑ i ∈ good s lam, f i := by
  have he : ((good s lam).filter fun i => ¬lam i ≤ 1) = large s lam := by
    ext i
    simp only [large, good, mem_filter, not_le]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, by linarith [h.2]⟩, h.2⟩
  rw [middle, ← he, sum_filter_add_sum_filter_not]

theorem abs_large_loss_le (s : Finset ι) (lam : ι → ℝ) :
    |∑ i ∈ large s lam, loss (lam i)| ≤ 3 * ∑ i ∈ large s lam, lam i := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have h : 1 < lam i := (mem_filter.mp hi).2
  rw [abs_of_nonneg (loss_nonneg (by linarith : 0 < lam i))]
  exact loss_le_of_large h

/-- The good part uses only the second and fourth moments on the middle
interval and the first moment above one. -/
theorem good_loss_moments (s : Finset ι) (lam : ι → ℝ) :
    |(∑ i ∈ good s lam, loss (lam i)) - moment (middle s lam) lam 2 / 2| ≤
      2 * (√(moment (middle s lam) lam 2) * √(moment (middle s lam) lam 4)) +
      3 * ∑ i ∈ large s lam, lam i := by
  rw [← sum_middle_add_large, add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add (taylor_sum_moments
    (fun i hi => (mem_filter.mp (mem_filter.mp hi).1).2)) (abs_large_loss_le s lam))

/-! ## Exceptional eigenvalues -/

/-- The number of omitted eigenvalues is at most four times their second moment. -/
theorem small_card_le (s : Finset ι) (lam : ι → ℝ) :
    ((small s lam).card : ℝ) ≤ 4 * moment (small s lam) lam 2 := by
  rw [moment, Finset.mul_sum]
  calc
    _ = ∑ _i ∈ small s lam, (1 : ℝ) := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h : lam i < 1 / 6 := (mem_filter.mp hi).2
      nlinarith [sq_nonneg (3 * lam i - 1 / 2)]

theorem small_subset_low (s : Finset ι) (lam : ι → ℝ) :
    small s lam ⊆ s.filter (fun i => lam i ≤ 1) := by
  intro i hi
  obtain ⟨hi', ht⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi', by linarith⟩

/-- The middle interval lies in the range controlled by (det-low). -/
theorem middle_subset_low (s : Finset ι) (lam : ι → ℝ) :
    middle s lam ⊆ s.filter (fun i => lam i ≤ 1) := by
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩

/-- A nonnegative reference term, e.g. (3/5) vᵀL₀v, can only increase
the squared discrepancy on the small eigenspaces. -/
theorem small_card_le_discrepancy {s : Finset ι} {lam a : ι → ℝ}
    (ha : ∀ i ∈ small s lam, 0 ≤ a i) :
    ((small s lam).card : ℝ) ≤
      4 * ∑ i ∈ s.filter (fun i => lam i ≤ 1), (3 * lam i - 1 - a i) ^ 2 := by
  refine (small_card_le s lam).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hs := small_subset_low s lam
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _)
  refine sum_le_sum fun i hi => ?_
  have ht : lam i < 1 / 6 := (mem_filter.mp hi).2
  nlinarith [mul_nonneg (ha i hi) (show 0 ≤ 1 - 3 * lam i by linarith), sq_nonneg (a i)]

/-- Counting by fourth moments is useful if the second moment has size δ
but the fourth has size mδ. -/
theorem small_card_le_fourth_of_subset {s t : Finset ι} {lam : ι → ℝ}
    (hs : small s lam ⊆ t) :
    ((small s lam).card : ℝ) ≤ 16 * moment t lam 4 := by
  unfold moment
  refine le_trans (b := 16 * ∑ i ∈ small s lam, (3 * lam i - 1) ^ 4) ?_
    (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity) (by norm_num))
  rw [Finset.mul_sum]
  calc
    _ = ∑ _i ∈ small s lam, (1 : ℝ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      have ht : lam i < 1 / 6 := (mem_filter.mp hi).2
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by linarith : 1 / 2 ≤ 1 - 3 * lam i) 4
      linarith

theorem small_card_le_fourth (s : Finset ι) (lam : ι → ℝ) :
    ((small s lam).card : ℝ) ≤ 16 * moment s lam 4 :=
  small_card_le_fourth_of_subset (filter_subset _ _)

theorem moment_four_mono {s t : Finset ι} (hs : s ⊆ t) (lam : ι → ℝ) :
    moment s lam 4 ≤ moment t lam 4 :=
  sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity

theorem large_card_le (s : Finset ι) (lam : ι → ℝ) :
    ((large s lam).card : ℝ) ≤ ∑ i ∈ large s lam, lam i := by
  calc
    _ = ∑ _i ∈ large s lam, (1 : ℝ) := by simp
    _ ≤ _ := sum_le_sum fun i hi => ((mem_filter.mp hi).2 : 1 < lam i).le

/-- The scalar absorption step for λ > 1 in (det-low). -/
theorem large_le_sixteen {a m b : ℝ} (ha : 1 < a) (hm : m ≤ 1 / 2)
    (h : 2 * a ≤ 1 + 3 * m / 4 + 2 * √(a * b)) : a ≤ 16 * b := by
  have hs : a ≤ 4 * √(a * b) := by linarith
  have hpos : 0 < a * b := Real.sqrt_pos.mp (by linarith)
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ a) hs 2
  rw [mul_pow, Real.sq_sqrt hpos.le] at hsq
  exact le_of_mul_le_mul_left (by linarith : a * a ≤ a * (16 * b)) (by linarith)

/-- Summing the absorption step requires only the error energy on the
large eigenspaces. -/
theorem large_mass_le {s : Finset ι} {lam b : ι → ℝ} {m : ℝ} (hm : m ≤ 1 / 2)
    (h : ∀ i ∈ large s lam, 2 * lam i ≤ 1 + 3 * m / 4 + 2 * √(lam i * b i)) :
    ∑ i ∈ large s lam, lam i ≤ 16 * ∑ i ∈ large s lam, b i := by
  rw [Finset.mul_sum]
  exact sum_le_sum fun i hi => large_le_sixteen (mem_filter.mp hi).2 hm (h i hi)

/-! ## Restoring the small determinant -/

/-- Exact identity including the trace correction. -/
theorem neg_log_prod_eq {s : Finset ι} {lam : ι → ℝ} (hp : ∀ i ∈ s, 0 < lam i) :
    -log (∏ i ∈ s, 3 * lam i) =
      (∑ i ∈ s, (1 - 3 * lam i)) + ∑ i ∈ s, loss (lam i) := by
  rw [Real.log_prod (fun i hi => (mul_pos (by norm_num : (0 : ℝ) < 3) (hp i hi)).ne'),
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold loss
  ring

/-- The missing loss is controlled by the determinant on the small
eigenspace alone. Its trace correction saves at least half the dimension. -/
theorem small_loss_le_log {s : Finset ι} {lam : ι → ℝ}
    (hp : ∀ i ∈ small s lam, 0 < lam i) :
    (∑ i ∈ small s lam, loss (lam i)) ≤
      -log (∏ i ∈ small s lam, 3 * lam i) - ((small s lam).card : ℝ) / 2 := by
  rw [neg_log_prod_eq hp]
  have h : ((small s lam).card : ℝ) / 2 ≤ ∑ i ∈ small s lam, (1 - 3 * lam i) := by
    calc
      _ = ∑ _i ∈ small s lam, (1 / 2 : ℝ) := by simp; ring
      _ ≤ _ := by
        refine sum_le_sum fun i hi => ?_
        have ht : lam i < 1 / 6 := (mem_filter.mp hi).2
        linarith
  linarith

/-- The paper's missing-eigenvalue bound when B is the volume difference. -/
theorem abs_small_loss_le {s : Finset ι} {lam : ι → ℝ} {B : ℝ}
    (hp : ∀ i ∈ small s lam, 0 < lam i)
    (hdet : -log (∏ i ∈ small s lam, 3 * lam i) ≤ B + (small s lam).card) :
    |∑ i ∈ small s lam, loss (lam i)| ≤ B + ((small s lam).card : ℝ) / 2 := by
  rw [abs_of_nonneg (sum_nonneg fun i hi => loss_nonneg (hp i hi))]
  exact (small_loss_le_log hp).trans (by linarith)

/-- Recenter the quadratic term at (9/25)δ. Its half gives the coefficient
9/50 in the logarithmic asymptotic. -/
theorem good_loss_centered (s : Finset ι) (lam : ι → ℝ) (δ : ℝ) :
    |(∑ i ∈ good s lam, loss (lam i)) - 9 / 50 * δ| ≤
      |moment (middle s lam) lam 2 - 9 / 25 * δ| / 2 +
      2 * (√(moment (middle s lam) lam 2) * √(moment (middle s lam) lam 4)) +
      3 * ∑ i ∈ large s lam, lam i := by
  have h := abs_sub_le (∑ i ∈ good s lam, loss (lam i))
    (moment (middle s lam) lam 2 / 2) (9 / 50 * δ)
  rw [show moment (middle s lam) lam 2 / 2 - 9 / 50 * δ =
      (moment (middle s lam) lam 2 - 9 / 25 * δ) / 2 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  exact h.trans (by linarith [good_loss_moments s lam])

/-- Reduction to scalar moments, large-eigenvalue mass and a separate
small determinant estimate. No spectral control at zero is implicit. -/
theorem neg_log_prod_moments {s : Finset ι} {lam : ι → ℝ} {B : ℝ} (δ : ℝ)
    (hp : ∀ i ∈ s, 0 < lam i)
    (hdet : -log (∏ i ∈ small s lam, 3 * lam i) ≤ B + (small s lam).card) :
    |-log (∏ i ∈ s, 3 * lam i) - ((∑ i ∈ s, (1 - 3 * lam i)) + 9 / 50 * δ)| ≤
      B + ((small s lam).card : ℝ) / 2 +
      (|moment (middle s lam) lam 2 - 9 / 25 * δ| / 2 +
      2 * (√(moment (middle s lam) lam 2) * √(moment (middle s lam) lam 4)) +
      3 * ∑ i ∈ large s lam, lam i) := by
  rw [neg_log_prod_eq hp, add_sub_add_left_eq_sub,
    ← sum_small_add_good s lam (fun i => loss (lam i)), add_sub_assoc]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_small_loss_le (fun i hi => hp i (mem_filter.mp hi).1) hdet)
    (good_loss_centered s lam δ))

/-! ## From squared approximation errors to the middle moments -/

/-- Perturbation of an unnormalized second moment. This also applies to any
finite list of coefficients, including lists with zero target entries. -/
theorem sum_sq_perturbation (s : Finset ι) (x a : ι → ℝ) :
    |(∑ i ∈ s, x i ^ 2) - ∑ i ∈ s, a i ^ 2| ≤
      2 * (√(∑ i ∈ s, a i ^ 2) * √(∑ i ∈ s, (x i - a i) ^ 2)) +
      ∑ i ∈ s, (x i - a i) ^ 2 := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => |a i|) (fun i => |x i - a i|)
  simp only [sq_abs] at h
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)) le_rfl))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [show x i ^ 2 - a i ^ 2 = 2 * (a i * (x i - a i)) + (x i - a i) ^ 2 by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg (sq_nonneg (x i - a i))]

/-- On the middle interval small reference values cost m times their
squared norm. A discrepancy dominating the reference costs only its square. -/
theorem abs_cube_le_of_approx {x a m : ℝ} (hx : |x| ≤ 2) (ha : |a| ≤ m) :
    |x| ^ 3 ≤ 8 * (m * a ^ 2 + (x - a) ^ 2) := by
  have hm : 0 ≤ m := (abs_nonneg _).trans ha
  by_cases h : |x| ≤ 2 * |a|
  · calc
      _ ≤ (2 * |a|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h _
      _ = 8 * (|a| * a ^ 2) := by rw [← sq_abs a]; ring
      _ ≤ _ := by
        gcongr
        exact (mul_le_mul_of_nonneg_right ha (sq_nonneg a)).trans
          (le_add_of_nonneg_right (sq_nonneg _))
  · have he : |x| ≤ 2 * |x - a| := by
      have ht := abs_add_le (x - a) a
      rw [sub_add_cancel] at ht
      linarith
    have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [mul_pow, sq_abs (x - a)] at hs
    calc
      _ = |x| * |x| ^ 2 := by ring
      _ ≤ 2 * (2 ^ 2 * (x - a) ^ 2) :=
        mul_le_mul hx hs (sq_nonneg _) (by norm_num)
      _ ≤ _ := by linarith [mul_nonneg hm (sq_nonneg a)]

/-- Cubic error from the diagonal approximation in (det-low). -/
theorem middle_cube_le {s : Finset ι} {lam a : ι → ℝ} {m : ℝ}
    (ha : ∀ i ∈ middle s lam, |a i| ≤ m) :
    ∑ i ∈ middle s lam, |3 * lam i - 1| ^ 3 ≤
      8 * (m * (∑ i ∈ middle s lam, a i ^ 2) +
        ∑ i ∈ middle s lam, (3 * lam i - 1 - a i) ^ 2) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine sum_le_sum fun i hi => abs_cube_le_of_approx ?_ (ha i hi)
  have hlo : 1 / 6 ≤ lam i := (mem_filter.mp (mem_filter.mp hi).1).2
  have hhi : lam i ≤ 1 := (mem_filter.mp hi).2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem middle_fourth_le {s : Finset ι} {lam a : ι → ℝ} {m : ℝ}
    (ha : ∀ i ∈ middle s lam, |a i| ≤ m) :
    moment (middle s lam) lam 4 ≤
      16 * (m * (∑ i ∈ middle s lam, a i ^ 2) +
        ∑ i ∈ middle s lam, (3 * lam i - 1 - a i) ^ 2) := by
  have h : moment (middle s lam) lam 4 ≤ 2 * ∑ i ∈ middle s lam, |3 * lam i - 1| ^ 3 := by
    rw [moment, Finset.mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hlo : 1 / 6 ≤ lam i := (mem_filter.mp (mem_filter.mp hi).1).2
    have hhi : lam i ≤ 1 := (mem_filter.mp hi).2
    have hx : |3 * lam i - 1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have he (z : ℝ) : z ^ 4 = |z| * |z| ^ 3 := by
      rw [← pow_succ', ← abs_pow, abs_of_nonneg (show 0 ≤ z ^ 4 by positivity)]
    rw [he]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  linarith [middle_cube_le ha]

/-! ## Quantitative version of (det-rem) -/

/-- Absolute error in the middle second moment given the squared norm of
a reference family and the squared distance to that family. -/
theorem middle_second_of_approx {s : Finset ι} {lam a : ι → ℝ} {δ E L : ℝ}
    (hsize : ∑ i ∈ middle s lam, a i ^ 2 ≤ 9 / 25 * δ)
    (hmiss : 9 / 25 * δ - (∑ i ∈ middle s lam, a i ^ 2) ≤ L)
    (herr : ∑ i ∈ middle s lam, (3 * lam i - 1 - a i) ^ 2 ≤ E) :
    |moment (middle s lam) lam 2 - 9 / 25 * δ| ≤
      2 * (√(9 / 25 * δ) * √E) + E + L := by
  refine (abs_sub_le _ (∑ i ∈ middle s lam, a i ^ 2) _).trans (add_le_add ?_ ?_)
  · refine (sum_sq_perturbation (middle s lam) (fun i => 3 * lam i - 1) a).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul
      (Real.sqrt_le_sqrt hsize) (Real.sqrt_le_sqrt herr)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)) herr
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsize)]
    exact hmiss

theorem good_loss_of_approx {s : Finset ι} {lam a : ι → ℝ} {m δ E L H : ℝ}
    (hm : 0 ≤ m) (ha : ∀ i ∈ middle s lam, |a i| ≤ m)
    (hsize : ∑ i ∈ middle s lam, a i ^ 2 ≤ 9 / 25 * δ)
    (hmiss : 9 / 25 * δ - (∑ i ∈ middle s lam, a i ^ 2) ≤ L)
    (herr : ∑ i ∈ middle s lam, (3 * lam i - 1 - a i) ^ 2 ≤ E)
    (hlarge : ∑ i ∈ large s lam, lam i ≤ H) :
    |(∑ i ∈ good s lam, loss (lam i)) - 9 / 50 * δ| ≤
      √(9 / 25 * δ) * √E + (E + L) / 2 + 16 * (m * (9 / 25 * δ) + E) + 3 * H := by
  have ht := taylor_sum_le (s := middle s lam) (lam := lam)
    (fun i hi => (mem_filter.mp (mem_filter.mp hi).1).2)
  have hc := middle_cube_le ha
  have hq := middle_second_of_approx hsize hmiss herr
  have hg := abs_sub_le (∑ i ∈ middle s lam, loss (lam i))
    (moment (middle s lam) lam 2 / 2) (9 / 50 * δ)
  rw [show moment (middle s lam) lam 2 / 2 - 9 / 50 * δ =
      (moment (middle s lam) lam 2 - 9 / 25 * δ) / 2 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hg
  rw [← sum_middle_add_large, add_sub_right_comm]
  refine (abs_add_le _ _).trans ?_
  linarith [abs_large_loss_le s lam, mul_le_mul_of_nonneg_left hsize hm]

/-- Product of square roots at the two different moment scales. -/
private theorem sqrt_scale {A K m δ : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hm : 0 ≤ m) (hδ : 0 ≤ δ) :
    √(A * δ) * √(K * m * δ) = √A * √K * (√m * δ) := by
  rw [Real.sqrt_mul hA, Real.sqrt_mul (mul_nonneg hK hm), Real.sqrt_mul hK]
  calc
    _ = √A * √K * (√m * (√δ ^ 2)) := by ring
    _ = _ := by rw [Real.sq_sqrt hδ]

private theorem scale_le {m δ : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1) (hδ : 0 ≤ δ) :
    m * δ ≤ √m * δ := by
  refine mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le ?_) hδ
  nlinarith

/-- Explicit (det-rem) from the middle diagonal approximation. The coefficient
K may be any common upper bound for the three indicated error constants. -/
theorem good_loss_scaled {s : Finset ι} {lam a : ι → ℝ} {m δ K : ℝ}
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (ha : ∀ i ∈ middle s lam, |a i| ≤ m)
    (hsize : ∑ i ∈ middle s lam, a i ^ 2 ≤ 9 / 25 * δ)
    (hmiss : 9 / 25 * δ - (∑ i ∈ middle s lam, a i ^ 2) ≤ K * m * δ)
    (herr : ∑ i ∈ middle s lam, (3 * lam i - 1 - a i) ^ 2 ≤ K * m * δ)
    (hlarge : ∑ i ∈ large s lam, lam i ≤ K * m * δ) :
    |(∑ i ∈ good s lam, loss (lam i)) - 9 / 50 * δ| ≤
      (3 / 5 * √K + 144 / 25 + 20 * K) * (√m * δ) := by
  refine (good_loss_of_approx hm ha hsize hmiss herr hlarge).trans ?_
  rw [sqrt_scale (by norm_num : (0 : ℝ) ≤ 9 / 25) hK hm hδ]
  have hr : √(9 / 25 : ℝ) = 3 / 5 := by
    rw [show (9 / 25 : ℝ) = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hr]
  have h := scale_le hm hm' hδ
  linarith only [h, mul_le_mul_of_nonneg_left h hK]

/-- Full spectral reduction with the error energy on λ ≤ 1. The same
energy supplies the small dimension and the middle approximation error.
B can be a signed volume difference. -/
theorem neg_log_prod_scaled {s : Finset ι} {lam a : ι → ℝ} {m δ K B : ℝ}
    (hp : ∀ i ∈ s, 0 < lam i)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (ha0 : ∀ i ∈ small s lam, 0 ≤ a i)
    (ha : ∀ i ∈ middle s lam, |a i| ≤ m)
    (hsize : ∑ i ∈ middle s lam, a i ^ 2 ≤ 9 / 25 * δ)
    (hmiss : 9 / 25 * δ - (∑ i ∈ middle s lam, a i ^ 2) ≤ K * m * δ)
    (herr : ∑ i ∈ s.filter (fun i => lam i ≤ 1), (3 * lam i - 1 - a i) ^ 2 ≤ K * m * δ)
    (hlarge : ∑ i ∈ large s lam, lam i ≤ K * m * δ)
    (hdet : -log (∏ i ∈ small s lam, 3 * lam i) ≤ B + (small s lam).card) :
    |-log (∏ i ∈ s, 3 * lam i) - ((∑ i ∈ s, (1 - 3 * lam i)) + 9 / 50 * δ)| ≤
      B + (3 / 5 * √K + 144 / 25 + 22 * K) * (√m * δ) := by
  have he : ∑ i ∈ middle s lam, (3 * lam i - 1 - a i) ^ 2 ≤ K * m * δ :=
    (sum_le_sum_of_subset_of_nonneg (middle_subset_low s lam) fun _ _ _ => sq_nonneg _).trans herr
  have hg := good_loss_scaled hm hm' hδ hK ha hsize hmiss he hlarge
  have hd := small_card_le_discrepancy ha0
  have hs := abs_small_loss_le (fun i hi => hp i (mem_filter.mp hi).1) hdet
  rw [neg_log_prod_eq hp, add_sub_add_left_eq_sub,
    ← sum_small_add_good s lam (fun i => loss (lam i)), add_sub_assoc]
  refine (abs_add_le _ _).trans ?_
  linarith only [hs, hd, herr, hg, mul_le_mul_of_nonneg_left (scale_le hm hm' hδ) hK]

/-! ## Reduction using only moments and the small determinant -/

/-- A direct quantitative version of (det-rem) from middle moments.
No fourth moment above one is needed. -/
theorem good_loss_scaled_of_moments {s : Finset ι} {lam : ι → ℝ} {m δ K : ℝ}
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hsecond : |moment (middle s lam) lam 2 - 9 / 25 * δ| ≤ K * √m * δ)
    (hfourth : moment (middle s lam) lam 4 ≤ K * m * δ)
    (hlarge : ∑ i ∈ large s lam, lam i ≤ K * m * δ) :
    |(∑ i ∈ good s lam, loss (lam i)) - 9 / 50 * δ| ≤
      (7 / 2 * K + 2 * (√(9 / 25 + K) * √K)) * (√m * δ) := by
  have h2 : moment (middle s lam) lam 2 ≤ (9 / 25 + K) * δ := by
    have hs : √m ≤ 1 := by simpa using Real.sqrt_le_sqrt hm'
    linarith only [(abs_le.mp hsecond).2,
      mul_le_mul_of_nonneg_left hs (mul_nonneg hK hδ)]
  have hprod := mul_le_mul (Real.sqrt_le_sqrt h2) (Real.sqrt_le_sqrt hfourth)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [sqrt_scale (by positivity) hK hm hδ] at hprod
  refine (good_loss_centered s lam δ).trans ?_
  linarith only [hsecond, hprod, hlarge, mul_le_mul_of_nonneg_left (scale_le hm hm' hδ) hK]

/-- Full determinant estimate with four scalar inputs. A fourth moment on
λ ≤ 1 controls both the middle Taylor remainder and the number of exceptions.
The determinant hypothesis is only on λ < 1/6. -/
theorem neg_log_prod_scaled_of_moments {s : Finset ι} {lam : ι → ℝ} {m δ K B : ℝ}
    (hp : ∀ i ∈ s, 0 < lam i)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hsecond : |moment (middle s lam) lam 2 - 9 / 25 * δ| ≤ K * √m * δ)
    (hfourth : moment (s.filter fun i => lam i ≤ 1) lam 4 ≤ K * m * δ)
    (hlarge : ∑ i ∈ large s lam, lam i ≤ K * m * δ)
    (hdet : -log (∏ i ∈ small s lam, 3 * lam i) ≤ B + (small s lam).card) :
    |-log (∏ i ∈ s, 3 * lam i) - ((∑ i ∈ s, (1 - 3 * lam i)) + 9 / 50 * δ)| ≤
      B + (23 / 2 * K + 2 * (√(9 / 25 + K) * √K)) * (√m * δ) := by
  have h4 := (moment_four_mono (middle_subset_low s lam) lam).trans hfourth
  have hg := good_loss_scaled_of_moments hm hm' hδ hK hsecond h4 hlarge
  have hd := small_card_le_fourth_of_subset (small_subset_low s lam)
  have hs := abs_small_loss_le (fun i hi => hp i (mem_filter.mp hi).1) hdet
  rw [neg_log_prod_eq hp, add_sub_add_left_eq_sub,
    ← sum_small_add_good s lam (fun i => loss (lam i)), add_sub_assoc]
  refine (abs_add_le _ _).trans ?_
  linarith only [hs, hd, hfourth, hg, mul_le_mul_of_nonneg_left (scale_le hm hm' hδ) hK]

/-! ## Alternative with global moments -/

/-- Below the expansion point the quadratic remainder is nonnegative,
including arbitrarily small positive eigenvalues. -/
theorem quadratic_le_loss {a : ℝ} (ha : 0 < a) (hu : a ≤ 1 / 3) :
    (3 * a - 1) ^ 2 / 2 ≤ loss a := by
  have hn : 0 ≤ 1 - 3 * a := by linarith
  have ht : |1 - 3 * a| < 1 := by rw [abs_of_nonneg hn]; linarith
  have h := sum_le_hasSum (range 2) (fun _ _ => by positivity)
    (Real.hasSum_pow_div_log_of_abs_lt_one ht)
  norm_num [sum_range_succ] at h
  unfold loss
  linarith

/-- The small eigenvalues cost at most B + 3d/8 after subtracting their
quadratic term as well as their linear term. -/
theorem small_quadratic_error {s : Finset ι} {lam : ι → ℝ} {B : ℝ}
    (hp : ∀ i ∈ small s lam, 0 < lam i)
    (hdet : -log (∏ i ∈ small s lam, 3 * lam i) ≤ B + (small s lam).card) :
    |(∑ i ∈ small s lam, loss (lam i)) - moment (small s lam) lam 2 / 2| ≤
      B + 3 / 8 * (small s lam).card := by
  have h : moment (small s lam) lam 2 / 2 ≤ ∑ i ∈ small s lam, loss (lam i) := by
    rw [moment, Finset.sum_div]
    refine sum_le_sum fun i hi => quadratic_le_loss (hp i hi) ?_
    have hl : lam i < 1 / 6 := (mem_filter.mp hi).2
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith [small_loss_le_log hp, small_card_le s lam]

/-- If global moments are available there is no need for any upper cutoff
or separate bound on the high tail. -/
theorem neg_log_prod_all_moments {s : Finset ι} {lam : ι → ℝ} {B : ℝ}
    (hp : ∀ i ∈ s, 0 < lam i)
    (hdet : -log (∏ i ∈ small s lam, 3 * lam i) ≤ B + (small s lam).card) :
    |-log (∏ i ∈ s, 3 * lam i) - ((∑ i ∈ s, (1 - 3 * lam i)) + moment s lam 2 / 2)| ≤
      B + 6 * moment s lam 4 + 2 * (√(moment s lam 2) * √(moment s lam 4)) := by
  have hs := small_quadratic_error (fun i hi => hp i (mem_filter.mp hi).1) hdet
  have hg := taylor_sum_moments (s := good s lam) (lam := lam) fun i hi => (mem_filter.mp hi).2
  have hsub : good s lam ⊆ s := filter_subset _ _
  have h2 : moment (good s lam) lam 2 ≤ moment s lam 2 :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  have h4 := moment_four_mono hsub lam
  have hprod := mul_le_mul (Real.sqrt_le_sqrt h2) (Real.sqrt_le_sqrt h4)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have he : moment s lam 2 = moment (small s lam) lam 2 + moment (good s lam) lam 2 :=
    (sum_small_add_good s lam (fun i => (3 * lam i - 1) ^ 2)).symm
  rw [neg_log_prod_eq hp, add_sub_add_left_eq_sub,
    ← sum_small_add_good s lam (fun i => loss (lam i)), show moment s lam 2 / 2 = (moment (small s lam) lam 2 +
      moment (good s lam) lam 2) / 2 by rw [he], add_div, add_sub_add_comm]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · linarith only [hs, small_card_le_fourth s lam]
  · linarith only [hg, hprod]

end CubeSections.Spectrum


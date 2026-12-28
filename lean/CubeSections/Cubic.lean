-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry

@[expose] public section
noncomputable section
namespace CubeSections.Cubic

open Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius

/-! Section 5. The weights can vanish. The definitions of
`sqW`, `error` and `delta` agree by reduction with those of `Weighted`. -/

variable {ι : Type*} [Fintype ι]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def sqW (w l : ι → ℝ) : ℝ := ∑ i, w i * l i ^ 2
def error (w l ρ : ι → ℝ) : ℝ := sqW w (fun i => l i - (3/2) * ρ i)
def delta (ρ : ι → ℝ) : ℝ := ∑ i, ρ i ^ 2
def bad (m : ℝ) (l : ι → ℝ) (i : ι) : ℝ := if 3*m < l i then l i else 0
def badMass (m : ℝ) (w l : ι → ℝ) : ℝ := ∑ i, bad m l i * (w i * l i)

variable {w l ρ : ι → ℝ} {m : ℝ} {P P₀ Y Y' d : Matrix ι ι ℝ}

theorem delta_nonneg (ρ : ι → ℝ) : 0 ≤ delta ρ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem badMass_eq (m : ℝ) (w l : ι → ℝ) :
    badMass m w l = ∑ i with 3*m < l i, w i * l i ^ 2 := by
  rw [badMass, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold bad
  split <;> ring

theorem badMass_nonneg (hw : ∀ i, 0 ≤ w i) (l : ι → ℝ) (m : ℝ) :
    0 ≤ badMass m w l := by
  rw [badMass_eq]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

theorem badMass_le (hm : 0 ≤ m) (hr : ∀ i, ρ i ≤ m) (hw : ∀ i, 0 ≤ w i)
    (l : ι → ℝ) : badMass m w l ≤ 4 * error w l ρ := by
  rw [badMass_eq, Finset.sum_filter, error, sqW, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := hw i
  split
  · next h =>
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hi
    have ha : 0 ≤ l i := by linarith only [hm, h]
    have hb : l i ≤ 2 * (l i - 3/2 * ρ i) := by linarith only [hr i, h]
    nlinarith only [pow_le_pow_left₀ ha hb 2]
  · positivity

/-- Equation badindices from the first (diagonal) estimate of smallmixed. -/
theorem badindices {W L : Ω → ι → ℝ} {J : ℝ}
    (hm : 0 ≤ m) (hr : ∀ i, ρ i ≤ m) (hw : ∀ᵐ z ∂μ, ∀ i, 0 ≤ W z i)
    (he : Integrable (fun z => error (W z) (L z) ρ) μ)
    (hJ : (∫ z, error (W z) (L z) ρ ∂μ) ≤ J * m * delta ρ) :
    (∫ z, badMass m (W z) (L z) ∂μ) ≤ 4 * J * m * delta ρ := by
  have h := integral_mono_of_nonneg
    (f := fun z => badMass m (W z) (L z))
    (hw.mono fun _ hz => badMass_nonneg hz _ _) (he.const_mul 4)
    (hw.mono fun _ hz => badMass_le hm hr hz _)
  rw [integral_const_mul] at h
  linarith only [h, hJ]

def starP (P₀ : Matrix ι ι ℝ) := (3/2 : ℝ) • P₀

theorem fourth_le (hr : ∀ i, 0 ≤ ρ i) (hrm : ∀ i, ρ i ≤ m)
    (hp : ∀ i j, P₀ i j ^ 2 ≤ ρ i * ρ j) (hrow : ∀ i, ∑ j, P₀ i j ^ 2 = ρ i) :
    ∑ i, ∑ j, P₀ i j ^ 4 ≤ m * delta ρ := by
  rw [delta, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    _ ≤ ∑ j, (ρ i * m) * P₀ i j ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [show P₀ i j ^ 4 = P₀ i j ^ 2 * P₀ i j ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right
        ((hp i j).trans (mul_le_mul_of_nonneg_left (hrm j) (hr i))) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, hrow]; ring

theorem fourth_starP (hr : ∀ i, 0 ≤ ρ i) (hrm : ∀ i, ρ i ≤ m)
    (hp : ∀ i j, P₀ i j ^ 2 ≤ ρ i * ρ j) (hrow : ∀ i, ∑ j, P₀ i j ^ 2 = ρ i) :
    ∑ i, ∑ j, starP P₀ i j ^ 4 ≤ 81/16 * (m * delta ρ) := by
  calc
    _ = (3/2 : ℝ) ^ 4 * ∑ i, ∑ j, P₀ i j ^ 4 := by
      simp only [starP, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    _ ≤ _ := by
      have hc : (3/2 : ℝ) ^ 4 = 81/16 := by norm_num
      rw [hc]
      exact mul_le_mul_of_nonneg_left (fourth_le hr hrm hp hrow) (show (0:ℝ) ≤ 81/16 by norm_num)

/-- Row identity for an arbitrary symmetric projection. -/
theorem projection_row (hs : P₀ᵀ = P₀) (hi : P₀ * P₀ = P₀) (i : ι) :
    ∑ j, P₀ i j ^ 2 = P₀ i i := by
  have h : (P₀ * P₀ᵀ) i i = P₀ i i := by rw [hs, hi]
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, sq] using h

theorem projection_entry_sq (hs : P₀ᵀ = P₀) (hi : P₀ * P₀ = P₀) (i j : ι) :
    P₀ i j ^ 2 ≤ P₀ i i * P₀ j j := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => P₀ i a) (fun a => P₀ j a)
  have he : (∑ a, P₀ i a * P₀ j a) = P₀ i j := by
    change (P₀ * P₀ᵀ) i j = _
    rw [hs, hi]
  rw [he, projection_row hs hi, projection_row hs hi] at h
  exact h

theorem frobenius_sq (B : Matrix ι ι ℝ) : ‖B‖ ^ 2 = ∑ i, ∑ j, B i j ^ 2 := by
  have h : ‖B‖ ^ 2 = (B * Bᵀ).trace := by
    simpa using Matrix.frobenius_norm_sq_eq_trace B
  rw [h]
  simp [Matrix.trace, Matrix.mul_apply, sq]

variable [DecidableEq ι]

def R (w : ι → ℝ) (P : Matrix ι ι ℝ) :=
  diagonal (fun i => Real.sqrt (w i)) * P * diagonal (fun i => Real.sqrt (w i))

theorem R_apply (hw : ∀ i, 0 ≤ w i) (P : Matrix ι ι ℝ) (i j : ι) :
    R w P i j = Real.sqrt (w i * w j) * P i j := by
  rw [R, Matrix.mul_diagonal, Matrix.diagonal_mul, Real.sqrt_mul (hw i)]
  ring

/-! Entrywise estimates. We use Young's inequality with parameter √m in
order to integrate linear combinations of the available second moments. -/

theorem young (m a b : ℝ) (hm : 0 ≤ m) :
    2 * Real.sqrt m * |a * b| ≤ m * a ^ 2 + b ^ 2 := by
  rw [abs_mul]
  have h := sq_nonneg (Real.sqrt m * |a| - |b|)
  rw [sub_sq, mul_pow, Real.sq_sqrt hm, sq_abs, sq_abs] at h
  linarith only [h]

theorem frozen_entry {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hm : 0 ≤ m) (q y : ℝ) :
    2 * Real.sqrt m * |u * q ^ 2 * y| ≤ m * y ^ 2 + q ^ 4 := by
  rw [mul_assoc u, abs_mul, abs_of_nonneg hu]
  calc
    _ ≤ 2 * Real.sqrt m * |q ^ 2 * y| := by
      gcongr
      exact mul_le_of_le_one_left (abs_nonneg _) hu1
    _ ≤ _ := by
      rw [mul_comm (q ^ 2), show q ^ 4 = (q ^ 2) ^ 2 by ring]
      exact young _ _ _ hm

theorem original_entry {a b u p y : ℝ} (hm : 0 ≤ m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hy : |y| ≤ 2 * (u * Real.sqrt (a * b))) :
    2 * Real.sqrt m * |u * p ^ 2 * y| ≤ 2 * (m * a + b) * (u * p) ^ 2 := by
  have h := young m (Real.sqrt a) (Real.sqrt b) hm
  rw [abs_of_nonneg (by positivity), ← Real.sqrt_mul ha,
    Real.sq_sqrt ha, Real.sq_sqrt hb] at h
  rw [abs_mul, abs_of_nonneg (show 0 ≤ u * p ^ 2 by positivity)]
  calc
    _ ≤ 2 * Real.sqrt m * (u * p ^ 2 * (2 * (u * Real.sqrt (a * b)))) := by gcongr
    _ = 2 * (2 * Real.sqrt m * Real.sqrt (a * b)) * (u * p) ^ 2 := by ring
    _ ≤ _ := by gcongr

theorem regular_entry {a r u p q : ℝ} (hm : 0 ≤ m)
    (hp : p ^ 2 ≤ 3 * m * a) (hq : q ^ 2 ≤ 9/4 * m * r) (y : ℝ) :
    2 * Real.sqrt m * |u * (p ^ 2 - q ^ 2) * y| ≤
      m * (u * p - u * q) ^ 2 + m * (6 * a + 9/2 * r) * y ^ 2 := by
  rw [show u * (p ^ 2 - q ^ 2) * y = (u * p - u * q) * ((p + q) * y) by ring]
  refine (young _ _ _ hm).trans (add_le_add le_rfl ?_)
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith only [hp, hq, sq_nonneg (p - q)]

omit [Fintype ι] [DecidableEq ι] in
theorem root_le_one (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (i j : ι) :
    Real.sqrt (w i * w j) ≤ 1 := by
  exact Real.sqrt_le_one.mpr ((mul_le_of_le_one_right (hw i) (hw1 j)).trans (hw1 i))

theorem square_entry (hm : 0 ≤ m) (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, 0 ≤ ρ i) (hrm : ∀ i, ρ i ≤ m)
    (i j : ι) (hp : P i j ^ 2 ≤ l i * l j) (hp₀ : P₀ i j ^ 2 ≤ ρ i * ρ j)
    (hy : |Y i j| ≤ 2 * Real.sqrt (w i * l i * (w j * l j))) :
    2 * Real.sqrt m * |Real.sqrt (w i * w j) * (P i j ^ 2 - starP P₀ i j ^ 2) * Y i j| ≤
      m * (R w P i j - R w (starP P₀) i j) ^ 2 + starP P₀ i j ^ 4 +
      (m * (6 * l i + 9/2 * ρ i) + bad m l j / 3) * Y i j ^ 2 +
      (2 * m * l i + 2 * bad m l j) * R w P i j ^ 2 := by
  rw [R_apply hw, R_apply hw]
  have hi := hl i
  have hj := hl j
  have hri := hr i
  by_cases h : 3*m < l j
  · rw [bad, ite_eq_left h, mul_sub, sub_mul]
    have hy' : |Y i j| ≤ 2 * (Real.sqrt (w i * w j) * Real.sqrt (l i * l j)) := by
      rw [← Real.sqrt_mul (mul_nonneg (hw i) (hw j)),
        show w i * w j * (l i * l j) = w i * l i * (w j * l j) by ring]
      exact hy
    have ho := original_entry (p := P i j) hm hi hj (Real.sqrt_nonneg _) hy'
    have hf := frozen_entry (Real.sqrt_nonneg _) (root_le_one hw hw1 i j) hm
      (starP P₀ i j) (Y i j)
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity :
      0 ≤ 2 * Real.sqrt m)).trans ?_
    have he : 0 ≤ m * (Real.sqrt (w i * w j) * P i j -
        Real.sqrt (w i * w j) * starP P₀ i j) ^ 2 := by positivity
    have hu : m * Y i j ^ 2 ≤ (m * (6 * l i + 9/2 * ρ i) + l j / 3) * Y i j ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith only [h, show 0 ≤ m * (6 * l i + 9/2 * ρ i) by positivity]
    linarith only [ho, hf, he, hu]
  · rw [bad, ite_eq_right h, zero_div, add_zero, mul_zero, add_zero]
    have hp' : P i j ^ 2 ≤ 3 * m * l i := by
      rw [mul_comm (3*m)]
      exact hp.trans (mul_le_mul_of_nonneg_left (le_of_not_gt h) hi)
    have hq : starP P₀ i j ^ 2 ≤ 9/4 * m * ρ i := by
      rw [starP, Matrix.smul_apply, smul_eq_mul, mul_pow]
      linarith only [hp₀, mul_le_mul_of_nonneg_left (hrm j) hri]
    have hreg := regular_entry (u := Real.sqrt (w i * w j)) hm hp' hq (Y i j)
    have he : 0 ≤ 2 * m * l i * (Real.sqrt (w i * w j) * P i j) ^ 2 := by positivity
    linarith only [hreg, he, show 0 ≤ starP P₀ i j ^ 4 by positivity]

/-! Summing the row and column expenses. -/

omit [Fintype ι] [DecidableEq ι] in
theorem bad_nonneg (hl : ∀ i, 0 ≤ l i) (m : ℝ) (i : ι) : 0 ≤ bad m l i := by
  unfold bad
  split
  · exact hl i
  · exact le_rfl

omit [DecidableEq ι] in
theorem row_col_weight {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hrow : ∀ i, ∑ j, (Y i j ^ 2 + Y j i ^ 2) ≤ 8 * (w i * l i)) :
    (∑ i, ∑ j, (a i + b j) * Y i j ^ 2) ≤
      ∑ i, (a i + b i) * (8 * (w i * l i)) := by
  calc
    _ = ∑ i, ∑ j, (a i * Y i j ^ 2 + b i * Y j i ^ 2) := by
      simp only [add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => b j * Y i j ^ 2)]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hrow i) (add_nonneg (ha i) (hb i)))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      linarith only [mul_nonneg (ha i) (sq_nonneg (Y j i)),
        mul_nonneg (hb i) (sq_nonneg (Y i j))]

theorem R_weight (hm : 0 ≤ m) (hl : ∀ i, 0 ≤ l i)
    (hrow : ∀ i, ∑ j, (R w P i j ^ 2 + R w P j i ^ 2) ≤ 8 * (w i * l i)) :
    (∑ i, ∑ j, (2 * m * l i + 2 * bad m l j) * R w P i j ^ 2) ≤
      16 * m * sqW w l + 16 * badMass m w l := by
  refine (row_col_weight (a := fun i => 2 * m * l i) (b := fun i => 2 * bad m l i)
    (fun i => mul_nonneg (by positivity) (hl i))
    (fun i => mul_nonneg (by norm_num) (bad_nonneg hl m i)) hrow).trans_eq ?_
  rw [sqW, badMass, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [DecidableEq ι] in
theorem Y_weight (hm : 0 ≤ m) (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, 0 ≤ ρ i)
    (hrow : ∀ i, ∑ j, (Y i j ^ 2 + Y j i ^ 2) ≤ 8 * (w i * l i)) :
    (∑ i, ∑ j, (m * (6 * l i + 9/2 * ρ i) + bad m l j / 3) * Y i j ^ 2) ≤
      66 * m * sqW w l + 18 * m * delta ρ + 8/3 * badMass m w l := by
  refine (row_col_weight (a := fun i => m * (6 * l i + 9/2 * ρ i))
    (b := fun i => bad m l i / 3)
    (fun i => by have := hl i; have := hr i; positivity)
    (fun i => div_nonneg (bad_nonneg hl m i) (by norm_num)) hrow).trans ?_
  rw [sqW, delta, badMass, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  linarith only [mul_nonneg (mul_nonneg hm (hw i)) (sq_nonneg (l i - ρ i)),
    mul_nonneg (mul_nonneg hm (sub_nonneg.mpr (hw1 i))) (sq_nonneg (ρ i))]

/-! Deterministic replacements, with absolute values inside the double sum. -/

theorem replace_squares (hm : 0 ≤ m) (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, 0 ≤ ρ i) (hrm : ∀ i, ρ i ≤ m)
    (hp : ∀ i j, P i j ^ 2 ≤ l i * l j)
    (hp₀ : ∀ i j, P₀ i j ^ 2 ≤ ρ i * ρ j) (hrow₀ : ∀ i, ∑ j, P₀ i j ^ 2 = ρ i)
    (hR : ∀ i, ∑ j, (R w P i j ^ 2 + R w P j i ^ 2) ≤ 8 * (w i * l i))
    (hy : ∀ i j, |Y i j| ≤ 2 * Real.sqrt (w i * l i * (w j * l j)))
    (hY : ∀ i, ∑ j, (Y i j ^ 2 + Y j i ^ 2) ≤ 8 * (w i * l i)) :
    2 * Real.sqrt m * (∑ i, ∑ j,
      |Real.sqrt (w i * w j) * (P i j ^ 2 - starP P₀ i j ^ 2) * Y i j|) ≤
      m * (‖R w P - R w (starP P₀)‖ ^ 2 + 82 * sqW w l + 369/16 * delta ρ) +
      56/3 * badMass m w l := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      square_entry hm hw hw1 hl hr hrm i j (hp i j) (hp₀ i j) (hy i j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [frobenius_sq]
  simp only [Matrix.sub_apply]
  linarith only [h, R_weight hm hl hR, Y_weight hm hw hw1 hl hr hY, fourth_starP hr hrm hp₀ hrow₀]

theorem replace_factor (hm : 0 ≤ m) (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hr : ∀ i, 0 ≤ ρ i) (hrm : ∀ i, ρ i ≤ m)
    (hp₀ : ∀ i j, P₀ i j ^ 2 ≤ ρ i * ρ j) (hrow₀ : ∀ i, ∑ j, P₀ i j ^ 2 = ρ i)
    (Y Y' : Matrix ι ι ℝ) :
    2 * Real.sqrt m * (∑ i, ∑ j,
      |Real.sqrt (w i * w j) * starP P₀ i j ^ 2 * (Y i j - Y' i j)|) ≤
      m * (‖Y - Y'‖ ^ 2 + 81/16 * delta ρ) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      frozen_entry (Real.sqrt_nonneg _) (root_le_one hw hw1 i j) hm
        (starP P₀ i j) (Y i j - Y' i j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [frobenius_sq]
  simp only [Matrix.sub_apply]
  linarith only [h, fourth_starP hr hrm hp₀ hrow₀]

/-- With d i j = x i * q (x j), this reduces to Inertia.cubic. -/
def cubic (w : ι → ℝ) (d P Y : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, d i j * Real.sqrt (w i * w j) * P i j ^ 2 * Y i j

def discrepancy (w : ι → ℝ) (d P P₀ Y Y' : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, d i j * Real.sqrt (w i * w j) *
    (P i j ^ 2 * Y i j - starP P₀ i j ^ 2 * Y' i j)

omit [DecidableEq ι] in
theorem discrepancy_eq (w : ι → ℝ) (d P P₀ Y Y' : Matrix ι ι ℝ) :
    discrepancy w d P P₀ Y Y' = cubic w d P Y - cubic w d (starP P₀) Y' := by
  simp only [discrepancy, cubic, mul_sub, mul_assoc, Finset.sum_sub_distrib]

omit [DecidableEq ι] in
theorem discrepancy_le (hd : ∀ i j, |d i j| ≤ 1) (w : ι → ℝ) (P P₀ Y Y' : Matrix ι ι ℝ) :
    |discrepancy w d P P₀ Y Y'| ≤
      (∑ i, ∑ j, |Real.sqrt (w i * w j) * (P i j ^ 2 - starP P₀ i j ^ 2) * Y i j|) +
      (∑ i, ∑ j, |Real.sqrt (w i * w j) * starP P₀ i j ^ 2 * (Y i j - Y' i j)|) := by
  rw [discrepancy, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [mul_assoc, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (hd i j)).trans ?_
  refine le_trans (le_of_eq (congrArg abs ?_)) (abs_add_le _ _)
  ring

theorem discrepancy_young (hm : 0 ≤ m) (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, 0 ≤ ρ i) (hrm : ∀ i, ρ i ≤ m)
    (hp : ∀ i j, P i j ^ 2 ≤ l i * l j)
    (hp₀ : ∀ i j, P₀ i j ^ 2 ≤ ρ i * ρ j) (hrow₀ : ∀ i, ∑ j, P₀ i j ^ 2 = ρ i)
    (hR : ∀ i, ∑ j, (R w P i j ^ 2 + R w P j i ^ 2) ≤ 8 * (w i * l i))
    (hy : ∀ i j, |Y i j| ≤ 2 * Real.sqrt (w i * l i * (w j * l j)))
    (hY : ∀ i, ∑ j, (Y i j ^ 2 + Y j i ^ 2) ≤ 8 * (w i * l i))
    (hd : ∀ i j, |d i j| ≤ 1) (Y' : Matrix ι ι ℝ) :
    2 * Real.sqrt m * |discrepancy w d P P₀ Y Y'| ≤
      m * (‖R w P - R w (starP P₀)‖ ^ 2 + ‖Y - Y'‖ ^ 2 + 82 * sqW w l + 225/8 * delta ρ) +
      224/3 * error w l ρ := by
  refine (mul_le_mul_of_nonneg_left (discrepancy_le hd w P P₀ Y Y') (by positivity :
    0 ≤ 2 * Real.sqrt m)).trans ?_
  rw [mul_add]
  refine (add_le_add (replace_squares hm hw hw1 hl hr hrm hp hp₀ hrow₀ hR hy hY)
    (replace_factor hm hw hw1 hr hrm hp₀ hrow₀ Y Y')).trans ?_
  linarith only [badMass_le hm hrm hw l]

/-! Integration. Only the nonnegative majorants need integrability. -/

theorem integral_young {f g e b : Ω → ℝ} {G J δ : ℝ} (hm : 0 < m)
    (hf : ∀ᵐ z ∂μ, 0 ≤ f z) (hg : Integrable g μ) (he : Integrable e μ)
    (hb : Integrable b μ)
    (hG : (∫ z, g z ∂μ) ≤ G * δ) (hJ : (∫ z, e z ∂μ) ≤ J * m * δ)
    (hy : ∀ᵐ z ∂μ, 2 * Real.sqrt m * f z ≤ m * g z + e z + 2 * Real.sqrt m * b z) :
    (∫ z, f z ∂μ) ≤ (G + J) / 2 * (Real.sqrt m * δ) + ∫ z, b z ∂μ := by
  have hs : 0 < 2 * Real.sqrt m := by positivity
  have h := integral_mono_of_nonneg
    (f := fun z => 2 * Real.sqrt m * f z)
    (hf.mono fun _ hz => mul_nonneg hs.le hz)
    (((hg.const_mul m).add he).add (hb.const_mul (2 * Real.sqrt m))) hy
  rw [integral_add' ((hg.const_mul m).add he) (hb.const_mul (2 * Real.sqrt m)),
    integral_add' (hg.const_mul m) he, integral_const_mul, integral_const_mul,
    integral_const_mul] at h
  apply le_of_mul_le_mul_left _ hs
  refine h.trans ?_
  calc
    _ ≤ m * (G * δ) + J * m * δ + 2 * Real.sqrt m * ∫ z, b z ∂μ :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hG hm.le) hJ) le_rfl
    _ = _ := by ring_nf; rw [Real.sq_sqrt hm.le]; ring

omit [DecidableEq ι] in
/-- When m = 0 all nonnegative reference weights bounded by m vanish.
Taking t = 1 then preserves both products and the required upper bound on t. -/
theorem positive_scale (hm : 0 ≤ m) (hr : ∀ i, 0 ≤ ρ i) (hrm : ∀ i, ρ i ≤ m) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, ρ i ≤ t) ∧ m * delta ρ = t * delta ρ ∧
      Real.sqrt m * delta ρ = Real.sqrt t * delta ρ ∧ (m ≤ 1 → t ≤ 1) := by
  rcases hm.eq_or_lt with h | h
  · have hz : ∀ i, ρ i = 0 := fun i => le_antisymm ((hrm i).trans_eq h.symm) (hr i)
    refine ⟨1, zero_lt_one, fun i => by rw [hz]; norm_num, ?_, ?_, fun _ => le_rfl⟩ <;> simp [delta, hz]
  · exact ⟨m, h, hrm, rfl, rfl, id⟩

def replacementConstant (M J CR CY : ℝ) : ℝ :=
  (CR + CY + 82 * M + 225/8 + 224/3 * J) / 2

section Expectations

variable [IsProbabilityMeasure μ]
variable {W L : Ω → ι → ℝ} {B D U V : Ω → Matrix ι ι ℝ} {M J CR CY : ℝ}
variable (hm : 0 ≤ m) (hr : ∀ i, 0 ≤ ρ i) (hrm : ∀ i, ρ i ≤ m)
    (hp₀ : ∀ i j, P₀ i j ^ 2 ≤ ρ i * ρ j) (hrow₀ : ∀ i, ∑ j, P₀ i j ^ 2 = ρ i)
    (hw : ∀ᵐ z ∂μ, ∀ i, 0 ≤ W z i) (hw1 : ∀ᵐ z ∂μ, ∀ i, W z i ≤ 1)
    (hl : ∀ᵐ z ∂μ, ∀ i, 0 ≤ L z i)
    (hp : ∀ᵐ z ∂μ, ∀ i j, B z i j ^ 2 ≤ L z i * L z j)
    (hR : ∀ᵐ z ∂μ, ∀ i, ∑ j, (R (W z) (B z) i j ^ 2 + R (W z) (B z) j i ^ 2) ≤
      8 * (W z i * L z i))
    (hy : ∀ᵐ z ∂μ, ∀ i j, |U z i j| ≤ 2 * Real.sqrt (W z i * L z i * (W z j * L z j)))
    (hY : ∀ᵐ z ∂μ, ∀ i, ∑ j, (U z i j ^ 2 + U z j i ^ 2) ≤ 8 * (W z i * L z i))
    (hd : ∀ᵐ z ∂μ, ∀ i j, |D z i j| ≤ 1)
    (iM : Integrable (fun z => sqW (W z) (L z)) μ)
    (iJ : Integrable (fun z => error (W z) (L z) ρ) μ)
    (iR : Integrable (fun z => ‖R (W z) (B z) - R (W z) (starP P₀)‖ ^ 2) μ)
    (iY : Integrable (fun z => ‖U z - V z‖ ^ 2) μ)
    (hM : (∫ z, sqW (W z) (L z) ∂μ) ≤ M * delta ρ)
    (hJ : (∫ z, error (W z) (L z) ρ ∂μ) ≤ J * m * delta ρ)
    (hCR : (∫ z, ‖R (W z) (B z) - R (W z) (starP P₀)‖ ^ 2 ∂μ) ≤ CR * delta ρ)
    (hCY : (∫ z, ‖U z - V z‖ ^ 2 ∂μ) ≤ CY * delta ρ)

include hm hr hrm hp₀ hrow₀ hw hw1 iY hCY in
/-- Cost of only the Y substitution. It uses no estimates on P or L. -/
theorem replace_factor_integral :
    (∫ z, ∑ i, ∑ j, |Real.sqrt (W z i * W z j) * starP P₀ i j ^ 2 *
      (U z i j - V z i j)| ∂μ) ≤ (CY + 81/16) / 2 * (Real.sqrt m * delta ρ) := by
  obtain ⟨t, ht, hrt, _, hs, _⟩ := positive_scale hm hr hrm
  have ic : Integrable (fun _ : Ω => 81/16 * delta ρ) μ := integrable_const _
  have iz : Integrable (fun _ : Ω => (0 : ℝ)) μ := integrable_const _
  have h := integral_young (G := CY + 81/16) (J := 0) (δ := delta ρ)
    (f := fun z => ∑ i, ∑ j, |Real.sqrt (W z i * W z j) * starP P₀ i j ^ 2 *
      (U z i j - V z i j)|)
    ht (Filter.Eventually.of_forall fun _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (iY.add ic) iz iz
    (by
      rw [integral_add' iY ic, integral_const, probReal_univ, one_smul]
      linarith only [hCY])
    (by simp)
    (by
      filter_upwards [hw, hw1] with z w0 w1
      simp only [Pi.add_apply, mul_zero, add_zero]
      exact replace_factor ht.le w0 w1 hr hrt hp₀ hrow₀ (U z) (V z))
  rw [hs]
  simpa using h

include hm hr hrm hp₀ hrow₀ hw hw1 hl hp hR hy hY iM iJ iR hM hJ hCR in
/-- Cost of just replacing the squares, without any Y* hypothesis. -/
theorem replace_squares_integral :
    (∫ z, ∑ i, ∑ j, |Real.sqrt (W z i * W z j) *
      (B z i j ^ 2 - starP P₀ i j ^ 2) * U z i j| ∂μ) ≤
      (CR + 82 * M + 369/16 + 224/3 * J) / 2 * (Real.sqrt m * delta ρ) := by
  obtain ⟨t, ht, hrt, heq, hs, _⟩ := positive_scale hm hr hrm
  have ic : Integrable (fun _ : Ω => 369/16 * delta ρ) μ := integrable_const _
  have h := integral_young (G := CR + 82 * M + 369/16) (J := 224/3 * J) (δ := delta ρ)
    (f := fun z => ∑ i, ∑ j, |Real.sqrt (W z i * W z j) *
      (B z i j ^ 2 - starP P₀ i j ^ 2) * U z i j|)
    ht (Filter.Eventually.of_forall fun _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    ((iR.add (iM.const_mul 82)).add ic) (iJ.const_mul (224/3)) (integrable_const (0 : ℝ))
    (by
      rw [integral_add' (iR.add (iM.const_mul 82)) ic,
        integral_add' iR (iM.const_mul 82), integral_const_mul, integral_const,
        probReal_univ, one_smul]
      linarith only [hCR, hM])
    (by
      rw [integral_const_mul]
      rw [mul_assoc J, heq] at hJ
      linarith only [hJ])
    (by
      filter_upwards [hw, hw1, hl, hp, hR, hy, hY] with z w0 w1 l0 p r y yr
      simp only [Pi.add_apply, mul_zero, add_zero]
      refine (replace_squares ht.le w0 w1 l0 hr hrt p hp₀ hrow₀ r y yr).trans ?_
      linarith only [badMass_le ht.le hrt w0 (L z)])
  rw [hs]
  simpa using h

include hm hr hrm hp₀ hrow₀ hw hw1 hl hp hR hy hY hd iM iJ iR iY hM hJ hCR hCY

theorem integral_with_remainder {f b : Ω → ℝ}
    (hf : ∀ᵐ z ∂μ, 0 ≤ f z) (hb : Integrable b μ)
    (hle : ∀ᵐ z ∂μ, f z ≤ |discrepancy (W z) (D z) (B z) P₀ (U z) (V z)| + b z) :
    (∫ z, f z ∂μ) ≤ replacementConstant M J CR CY * (Real.sqrt m * delta ρ) +
      ∫ z, b z ∂μ := by
  obtain ⟨t, ht, hrt, heq, hs, _⟩ := positive_scale hm hr hrm
  rw [replacementConstant, hs]
  have ic : Integrable (fun _ : Ω => 225/8 * delta ρ) μ := integrable_const _
  refine integral_young (J := 224/3 * J) ht hf (((iR.add iY).add (iM.const_mul 82)).add ic)
    (iJ.const_mul (224/3)) hb ?_ ?_ ?_
  · rw [integral_add' ((iR.add iY).add (iM.const_mul 82)) ic,
      integral_add' (iR.add iY) (iM.const_mul 82), integral_add' iR iY,
      integral_const_mul, integral_const, probReal_univ, one_smul]
    linarith only [hCR, hCY, hM]
  · rw [integral_const_mul]
    rw [mul_assoc J, heq] at hJ
    linarith only [hJ]
  · filter_upwards [hw, hw1, hl, hp, hR, hy, hY, hd, hle] with z w0 w1 l0 p r y yr d hfz
    refine (mul_le_mul_of_nonneg_left hfz (by positivity : 0 ≤ 2 * Real.sqrt t)).trans ?_
    rw [mul_add]
    exact add_le_add (discrepancy_young ht.le w0 w1 l0 hr hrt p hp₀ hrow₀ r y yr d (V z)) le_rfl

/-- Absolute discrepancy in the two substitutions of equation cubicreplace. -/
theorem discrepancy_integral :
    (∫ z, |discrepancy (W z) (D z) (B z) P₀ (U z) (V z)| ∂μ) ≤
      replacementConstant M J CR CY * (Real.sqrt m * delta ρ) := by
  have h := integral_with_remainder hm hr hrm hp₀ hrow₀ hw hw1 hl hp hR hy hY hd
    iM iJ iR iY hM hJ hCR hCY
    (f := fun z => |discrepancy (W z) (D z) (B z) P₀ (U z) (V z)|)
    (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (integrable_const (0 : ℝ)) (Filter.Eventually.of_forall fun _ => le_of_eq (add_zero _).symm)
  simpa using h

/-- Equation cubicreplace. Only the fully frozen cubic requires an
additional estimate, for example via polynomial coordinates. -/
theorem cubicreplace {C : ℝ} (hm1 : m ≤ 1) (hC : 0 ≤ C)
    (iF : Integrable (fun z => |cubic (W z) (D z) (starP P₀) (V z)|) μ)
    (hF : (∫ z, |cubic (W z) (D z) (starP P₀) (V z)| ∂μ) ≤ C * m * delta ρ) :
    (∫ z, |cubic (W z) (D z) (B z) (U z)| ∂μ) ≤
      (replacementConstant M J CR CY + C) * (Real.sqrt m * delta ρ) := by
  have h := integral_with_remainder hm hr hrm hp₀ hrow₀ hw hw1 hl hp hR hy hY hd
    iM iJ iR iY hM hJ hCR hCY
    (f := fun z => |cubic (W z) (D z) (B z) (U z)|)
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) iF (by
      filter_upwards with z
      rw [discrepancy_eq]
      refine le_trans (le_of_eq (congrArg abs ?_)) (abs_add_le _ _)
      rw [sub_add_cancel])
  have hs : m ≤ Real.sqrt m := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [add_mul]
  refine h.trans (add_le_add le_rfl (hF.trans ?_))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (delta_nonneg ρ)) hC

end Expectations

/-! Equation diagreplace. Q is the actual weighted orthogonal projection,
a is v - μ, and Z = Q diag(a) Q. The Frobenius estimate for Z also follows
from the two substitutions in projreplace. -/

section Diagonal

variable {Q Q' Z Λ : Matrix ι ι ℝ} {a : ι → ℝ}

def diagDefect (w l a : ι → ℝ) (Λ : Matrix ι ι ℝ) : ℝ :=
  ∑ i, l i * |Λ i i - a i * w i * l i|

theorem sandwich_diag (hs : Qᵀ = Q) (hi : Q * Q = Q) (ha : ∀ i, |a i| ≤ 2) (i : ι) :
    |(Q * diagonal a * Q) i i| ≤ 2 * Q i i := by
  rw [Matrix.mul_apply, ← projection_row hs hi i, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hji : Q j i = Q i j := congrArg (fun M => M i j) hs
  rw [Matrix.mul_diagonal, hji, show Q i j * a j * Q i j = a j * Q i j ^ 2 by ring,
    abs_mul, abs_of_nonneg (sq_nonneg (Q i j))]
  exact mul_le_mul_of_nonneg_right (ha j) (sq_nonneg _)

omit [DecidableEq ι] in
theorem projected_diag_sq (hs : Qᵀ = Q) (hi : Q * Q = Q) (hz : Q * Z = Z) (i : ι) :
    Z i i ^ 2 ≤ Q i i * ∑ j, Z j i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Q i j) (fun j => Z j i)
  rw [← Matrix.mul_apply, hz, projection_row hs hi] at h
  exact h

theorem young_of_sq {x u v : ℝ} (hm : 0 ≤ m) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : x ^ 2 ≤ u * v) :
    2 * Real.sqrt m * |x| ≤ m * u + v := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hm, sq_abs]
  linarith only [mul_le_mul_of_nonneg_left hx hm, sq_nonneg (m * u - v)]

theorem diag_entry_estimate {x u v b : ℝ} (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b)
    (hx : x ^ 2 ≤ u * b * v) (habs : |x| ≤ 2 * (u * b)) :
    2 * Real.sqrt m * (b * |x|) ≤
      m * (u * b ^ 2 + 3 * v) + 4 * ((if 3*m < b then b else 0) * (u * b)) := by
  split
  · have hs := Real.sqrt_le_one.mpr hm1
    calc
      _ ≤ 2 * 1 * (b * (2 * (u * b))) := by gcongr
      _ ≤ _ := by linarith only [show 0 ≤ m * (u * b ^ 2 + 3 * v) by positivity]
  · next h =>
    linarith only [mul_le_mul_of_nonneg_left (young_of_sq hm (mul_nonneg hu hb) hv hx) hb,
      mul_le_mul_of_nonneg_right (le_of_not_gt h) hv]

theorem diag_young (hm : 0 ≤ m) (hm1 : m ≤ 1) (hw : ∀ i, 0 ≤ w i)
    (hl : ∀ i, 0 ≤ l i) (ha : ∀ i, |a i| ≤ 2)
    (hs : Qᵀ = Q) (hi : Q * Q = Q) (hq : ∀ i, Q i i = w i * l i)
    (hΛ : Λ = diagonal a * Q - Q * diagonal a * Q) :
    2 * Real.sqrt m * diagDefect w l a Λ ≤
      m * (sqW w l + 3 * ‖Q * diagonal a * Q‖ ^ 2) + 4 * badMass m w l := by
  let Z := Q * diagonal a * Q
  have hz : Q * Z = Z := by
    unfold Z
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hi]
  have hh (i : ι) :
      2 * Real.sqrt m * (l i * |Λ i i - a i * w i * l i|) ≤
        m * (w i * l i ^ 2 + 3 * ∑ j, Z j i ^ 2) + 4 * (bad m l i * (w i * l i)) := by
    have he : Λ i i - a i * w i * l i = -(Z i i) := by
      rw [hΛ, Matrix.sub_apply, Matrix.diagonal_mul, hq i]
      unfold Z
      ring
    have hb : |Z i i| ≤ 2 * (w i * l i) := by rw [← hq]; exact sandwich_diag hs hi ha i
    have hc := projected_diag_sq hs hi hz i
    rw [hq i] at hc
    rw [he, abs_neg]
    exact diag_entry_estimate hm hm1 (hw i) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (hl i) hc hb
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [frobenius_sq, Finset.sum_comm (f := fun i j => (Q * diagonal a * Q) i j ^ 2)]
  exact h

theorem sandwich_sq_le (ha : ∀ i, |a i| ≤ 2)
    (hΛ : Λ = diagonal a * Q - Q * diagonal a * Q) (Q' : Matrix ι ι ℝ) :
    ‖Q * diagonal a * Q‖ ^ 2 ≤
      8 * ‖Q - Q'‖ ^ 2 + 2 * ‖Λ - diagonal a * Q'‖ ^ 2 := by
  have he : Q * diagonal a * Q = diagonal a * (Q - Q') - (Λ - diagonal a * Q') := by
    rw [hΛ, Matrix.mul_sub]
    abel
  rw [he, frobenius_sq, frobenius_sq, frobenius_sq]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.sub_apply, Matrix.diagonal_mul]
  have h : a i ^ 2 ≤ 4 := by nlinarith only [abs_le.mp (ha i)]
  have hb := mul_le_mul_of_nonneg_right h (sq_nonneg ((Q - Q') i j))
  linarith only [hb, sq_nonneg (a i * (Q - Q') i j + (Λ - diagonal a * Q') i j)]

end Diagonal

section DiagonalIntegral

variable {W L A : Ω → ι → ℝ} {Q Q' Λ : Ω → Matrix ι ι ℝ} {M J CR CY : ℝ}

variable (hm : 0 ≤ m) (hm1 : m ≤ 1) (hr : ∀ i, 0 ≤ ρ i) (hrm : ∀ i, ρ i ≤ m)
    (hw : ∀ᵐ z ∂μ, ∀ i, 0 ≤ W z i) (hl : ∀ᵐ z ∂μ, ∀ i, 0 ≤ L z i)
    (ha : ∀ᵐ z ∂μ, ∀ i, |A z i| ≤ 2)
    (hs : ∀ᵐ z ∂μ, (Q z)ᵀ = Q z) (hi : ∀ᵐ z ∂μ, Q z * Q z = Q z)
    (hq : ∀ᵐ z ∂μ, ∀ i, Q z i i = W z i * L z i)
    (hΛ : ∀ᵐ z ∂μ, Λ z = diagonal (A z) * Q z - Q z * diagonal (A z) * Q z)
    (iM : Integrable (fun z => sqW (W z) (L z)) μ)
    (iJ : Integrable (fun z => error (W z) (L z) ρ) μ)
    (hM : (∫ z, sqW (W z) (L z) ∂μ) ≤ M * delta ρ)
    (hJ : (∫ z, error (W z) (L z) ρ ∂μ) ≤ J * m * delta ρ)

include hm hm1 hr hrm hw hl ha hs hi hq hΛ iM iJ hM hJ

/-- Use a direct bound for the squared Frobenius norm of the compression,
or any integrable upper bound for it. -/
theorem diagreplace_of_majorant {g : Ω → ℝ} {K : ℝ}
    (hz : ∀ᵐ z ∂μ, ‖Q z * diagonal (A z) * Q z‖ ^ 2 ≤ g z)
    (ig : Integrable g μ) (hg : (∫ z, g z ∂μ) ≤ K * delta ρ) :
    (∫ z, diagDefect (W z) (L z) (A z) (Λ z) ∂μ) ≤
      (M + 3 * K + 16 * J) / 2 * (Real.sqrt m * delta ρ) := by
  obtain ⟨t, ht, hrt, heq, hsqrt, ht1⟩ := positive_scale hm hr hrm
  rw [hsqrt]
  have hh := integral_young (G := M + 3 * K) (J := 16 * J) (δ := delta ρ)
    (f := fun z => diagDefect (W z) (L z) (A z) (Λ z))
    ht (by
      filter_upwards [hl] with z l0
      exact Finset.sum_nonneg fun i _ => mul_nonneg (l0 i) (abs_nonneg _))
    (iM.add (ig.const_mul 3)) (iJ.const_mul 16) (show Integrable (fun _ : Ω => (0 : ℝ)) μ from integrable_zero _ _ _)
    (by
      rw [integral_add' iM (ig.const_mul 3), integral_const_mul]
      linarith only [hM, hg])
    (by
      rw [integral_const_mul]
      rw [mul_assoc J, heq] at hJ
      linarith only [hJ])
    (by
      filter_upwards [hw, hl, ha, hs, hi, hq, hΛ, hz] with z w0 l0 a s i q y h
      simp only [Pi.add_apply, mul_zero, add_zero]
      refine (diag_young ht.le (ht1 hm1) w0 l0 a s i q y).trans ?_
      linarith only [mul_le_mul_of_nonneg_left h ht.le, badMass_le ht.le hrt w0 (L z)])
  simpa using hh

/-- Equation diagreplace from the two Frobenius estimates of projreplace,
with Q' = R* and the centered test A = v - μ. -/
theorem diagreplace
    (iR : Integrable (fun z => ‖Q z - Q' z‖ ^ 2) μ)
    (iY : Integrable (fun z => ‖Λ z - diagonal (A z) * Q' z‖ ^ 2) μ)
    (hCR : (∫ z, ‖Q z - Q' z‖ ^ 2 ∂μ) ≤ CR * delta ρ)
    (hCY : (∫ z, ‖Λ z - diagonal (A z) * Q' z‖ ^ 2 ∂μ) ≤ CY * delta ρ) :
    (∫ z, diagDefect (W z) (L z) (A z) (Λ z) ∂μ) ≤
      (M + 3 * (8 * CR + 2 * CY) + 16 * J) / 2 * (Real.sqrt m * delta ρ) := by
  refine diagreplace_of_majorant hm hm1 hr hrm hw hl ha hs hi hq hΛ iM iJ hM hJ
    ?_ ((iR.const_mul 8).add (iY.const_mul 2)) ?_
  · filter_upwards [ha, hΛ] with z a y
    exact sandwich_sq_le a y (Q' z)
  · rw [integral_add' (iR.const_mul 8) (iY.const_mul 2), integral_const_mul, integral_const_mul]
    linarith only [hCR, hCY]

end DiagonalIntegral

/-! Applying the estimates to a weighted projection. Symmetry and P W P = P
suffice, including at zero weights. -/

theorem weighted_gram (hw : ∀ i, 0 ≤ w i) (hs : Pᵀ = P)
    (hp : P * diagonal w * P = P) (i j : ι) :
    (∑ k, (P i k * Real.sqrt (w k)) * (P j k * Real.sqrt (w k))) = P i j := by
  calc
    _ = (P * diagonal w * Pᵀ) i j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply, mul_mul_mul_comm,
        Real.mul_self_sqrt (hw k)]
      ring
    _ = _ := by rw [hs, hp]

theorem weighted_row (hw : ∀ i, 0 ≤ w i) (hs : Pᵀ = P)
    (hp : P * diagonal w * P = P) (i : ι) :
    (∑ k, (P i k * Real.sqrt (w k)) ^ 2) = P i i := by
  simp only [sq]
  exact weighted_gram hw hs hp i i

theorem weighted_diag_nonneg (hw : ∀ i, 0 ≤ w i) (hs : Pᵀ = P)
    (hp : P * diagonal w * P = P) (i : ι) : 0 ≤ P i i := by
  rw [← weighted_row hw hs hp i]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem weighted_entry_sq (hw : ∀ i, 0 ≤ w i) (hs : Pᵀ = P)
    (hp : P * diagonal w * P = P) (i j : ι) :
    P i j ^ 2 ≤ P i i * P j j := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k => P i k * Real.sqrt (w k)) (fun k => P j k * Real.sqrt (w k))
  rwa [weighted_gram hw hs hp, weighted_row hw hs hp, weighted_row hw hs hp] at h

theorem weighted_R_row_col (hw : ∀ i, 0 ≤ w i) (hs : Pᵀ = P)
    (hp : P * diagonal w * P = P) (i : ι) :
    ∑ j, (R w P i j ^ 2 + R w P j i ^ 2) ≤ 8 * (w i * P i i) := by
  calc
    _ = 2 * w i * ∑ j, (P i j * Real.sqrt (w j)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have he : P j i = P i j := congrArg (fun M => M i j) hs
      simp only [R, Matrix.mul_diagonal, Matrix.diagonal_mul, he, mul_pow,
        Real.sq_sqrt (hw i)]
      ring
    _ ≤ _ := by
      rw [weighted_row hw hs hp]
      linarith only [mul_nonneg (hw i) (weighted_diag_nonneg hw hs hp i)]

theorem weighted_R_entry (hw : ∀ i, 0 ≤ w i) (hs : Pᵀ = P)
    (hp : P * diagonal w * P = P) (i j : ι) :
    |R w P i j| ≤ 2 * Real.sqrt (w i * P i i * (w j * P j j)) := by
  have h : |R w P i j| ≤ Real.sqrt (w i * P i i * (w j * P j j)) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, R_apply hw, mul_pow, Real.sq_sqrt (mul_nonneg (hw i) (hw j))]
    exact (mul_le_mul_of_nonneg_left (weighted_entry_sq hw hs hp i j)
      (mul_nonneg (hw i) (hw j))).trans_eq (by ring)
  linarith only [h, abs_nonneg (R w P i j)]

omit [Fintype ι] [DecidableEq ι] in
theorem transpose_entry (hy : ∀ i j, |Y i j| ≤ 2 * Real.sqrt (w i * l i * (w j * l j)))
    (i j : ι) : |Yᵀ i j| ≤ 2 * Real.sqrt (w i * l i * (w j * l j)) := by
  rw [mul_comm (w i * l i)]
  exact hy j i

omit [DecidableEq ι] in
theorem transpose_row_col (hy : ∀ i, ∑ j, (Y i j ^ 2 + Y j i ^ 2) ≤ 8 * (w i * l i))
    (i : ι) : ∑ j, (Yᵀ i j ^ 2 + Yᵀ j i ^ 2) ≤ 8 * (w i * l i) := by
  simpa only [Matrix.transpose_apply, add_comm] using hy i

theorem transpose_frobenius (Y Y' : Matrix ι ι ℝ) :
    ‖Yᵀ - Y'ᵀ‖ ^ 2 = ‖Y - Y'‖ ^ 2 := by
  rw [← Matrix.transpose_sub, Matrix.frobenius_norm_transpose]

omit [Fintype ι] [DecidableEq ι] in
theorem product_test {x y : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (i j : ι) : |x i * y j| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hx i)).trans (hy j)

theorem reference_fourth {N k : ℕ} (S : Section N k) :
    ∑ i, ∑ j, S.P i j ^ 4 ≤ S.m * S.δ :=
  fourth_le S.ρ_nonneg S.ρ_le_m (projection_entry_sq S.projection_symm S.projection_sq)
    (projection_row S.projection_symm S.projection_sq)

theorem section_m_le_one {N k : ℕ} (S : Section N k) : S.m ≤ 1 := by
  refine Finset.sup'_le _ _ fun i _ => ?_
  have h : S.P i i ^ 2 ≤ S.P i i := by
    refine le_trans ?_ (projection_row S.projection_symm S.projection_sq i).le
    exact Finset.single_le_sum (f := fun j => S.P i j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  change S.P i i ≤ 1
  nlinarith

section Application

variable {N k : ℕ} [IsProbabilityMeasure μ]
variable {W : Ω → Fin N → ℝ} {B D U V : Ω → Matrix (Fin N) (Fin N) ℝ}
variable {M J CR CY C : ℝ}

/-- Specialization of cubicreplace to the geometry of a section. B is the
variable normal matrix. U and V denote the two tests Y and Y* in the paper. -/
theorem cubicreplace_section (S : Section N k)
    (hw : ∀ᵐ z ∂μ, ∀ i, 0 ≤ W z i) (hw1 : ∀ᵐ z ∂μ, ∀ i, W z i ≤ 1)
    (hs : ∀ᵐ z ∂μ, (B z)ᵀ = B z) (hp : ∀ᵐ z ∂μ, B z * diagonal (W z) * B z = B z)
    (hy : ∀ᵐ z ∂μ, ∀ i j, |U z i j| ≤
      2 * Real.sqrt (W z i * B z i i * (W z j * B z j j)))
    (hY : ∀ᵐ z ∂μ, ∀ i, ∑ j, (U z i j ^ 2 + U z j i ^ 2) ≤ 8 * (W z i * B z i i))
    (hd : ∀ᵐ z ∂μ, ∀ i j, |D z i j| ≤ 1)
    (iM : Integrable (fun z => sqW (W z) (B z).diag) μ)
    (iJ : Integrable (fun z => error (W z) (B z).diag S.ρ) μ)
    (iR : Integrable (fun z => ‖R (W z) (B z) - R (W z) (starP S.P)‖ ^ 2) μ)
    (iY : Integrable (fun z => ‖U z - V z‖ ^ 2) μ)
    (hM : (∫ z, sqW (W z) (B z).diag ∂μ) ≤ M * S.δ)
    (hJ : (∫ z, error (W z) (B z).diag S.ρ ∂μ) ≤ J * S.m * S.δ)
    (hCR : (∫ z, ‖R (W z) (B z) - R (W z) (starP S.P)‖ ^ 2 ∂μ) ≤ CR * S.δ)
    (hCY : (∫ z, ‖U z - V z‖ ^ 2 ∂μ) ≤ CY * S.δ)
    (hC : 0 ≤ C) (iF : Integrable (fun z => |cubic (W z) (D z) (starP S.P) (V z)|) μ)
    (hF : (∫ z, |cubic (W z) (D z) (starP S.P) (V z)| ∂μ) ≤ C * S.m * S.δ) :
    (∫ z, |cubic (W z) (D z) (B z) (U z)| ∂μ) ≤
      (replacementConstant M J CR CY + C) * (Real.sqrt S.m * S.δ) := by
  refine cubicreplace (P₀ := S.P) (L := fun z => (B z).diag) S.m_pos.le S.ρ_nonneg S.ρ_le_m
    (projection_entry_sq S.projection_symm S.projection_sq)
    (projection_row S.projection_symm S.projection_sq) hw hw1 ?_ ?_ ?_ hy hY hd
    iM iJ iR iY hM hJ hCR hCY (section_m_le_one S) hC iF hF
  · filter_upwards [hw, hs, hp] with z w0 s p
    exact weighted_diag_nonneg (P := B z) w0 s p
  · filter_upwards [hw, hs, hp] with z w0 s p
    exact weighted_entry_sq w0 s p
  · filter_upwards [hw, hs, hp] with z w0 s p
    exact weighted_R_row_col w0 s p

end Application

end CubeSections.Cubic

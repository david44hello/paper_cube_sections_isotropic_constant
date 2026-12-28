-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeSections.Analysis

@[expose] public section

noncomputable section

namespace CubeSections.FourthMoment

/-!
# Fourth moment of the centered Gram matrix, §8

Work at each sample in an orthonormal eigenbasis of V = U - (2/3) I.
The rows of A are expressed in this basis and v lists the eigenvalues of V.
The choice of basis may depend on the sample. Only scalar invariant
integrands will require integrability.

* `gram_second_moment` and `gram_fourth_moment` give the two bounds of
  (det-four), with explicit constants from the inverse lemma.
* `fourth_moment` takes the individual mean-zero identities (det-test).
* `fourth_moment_of_cutoff` starts at (cut) for a general cutoff sequence.
* `testPath_deriv` and `fieldPartial_deriv` verify the differentiated tests
  in the fixed eigenbasis at each point.
-/

open Finset Real MeasureTheory

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Trace of a power in eigenvalue coordinates. -/
def trPower (v : κ → ℝ) (p : ℕ) : ℝ := ∑ k, v k ^ p

/-- The inverse energy tr[U(T - 3I/2)²]. -/
def inverseEnergy (v : κ → ℝ) : ℝ :=
  ∑ k, (v k + 2 / 3) * ((v k + 2 / 3)⁻¹ - 3 / 2) ^ 2

def weight (x : ι → ℝ) (i : ι) : ℝ := 1 - x i ^ 2

def rho (A : κ → ι → ℝ) (i : ι) : ℝ := ∑ k, A k i ^ 2

/-- Entry of Pₚ = Aᵀ Vᵖ A. -/
def kernel (A : κ → ι → ℝ) (v : κ → ℝ) (p : ℕ) (i j : ι) : ℝ :=
  ∑ k, v k ^ p * (A k i * A k j)

def test (A : κ → ι → ℝ) (v : κ → ℝ) (i : ι) : ℝ := kernel A v 3 i i

omit [Fintype ι] in
theorem kernel_diag (A : κ → ι → ℝ) (v : κ → ℝ) (p : ℕ) (i : ι) :
    kernel A v p i i = ∑ k, v k ^ p * A k i ^ 2 := by
  simp only [kernel, sq]

omit [Fintype κ] in
/-- The eigenvalue upper bound uses only the diagonal of A W Aᵀ. -/
theorem eigenvalue_le_one {A : κ → ι → ℝ} {v : κ → ℝ} {x : ι → ℝ}
    (hrow : ∀ k, ∑ i, A k i ^ 2 = 1)
    (hdiag : ∀ k, ∑ i, weight x i * A k i ^ 2 = v k + 2 / 3)
    (k : κ) : v k + 2 / 3 ≤ 1 := by
  rw [← hdiag k, ← hrow k]
  refine sum_le_sum fun i _ => ?_
  unfold weight
  nlinarith [mul_nonneg (sq_nonneg (x i)) (sq_nonneg (A k i))]

theorem centered_square_le {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    (u - 2 / 3) ^ 2 ≤ 4 / 9 * (u * (u⁻¹ - 3 / 2) ^ 2) := by
  have he : 4 / 9 * (u * (u⁻¹ - 3 / 2) ^ 2) = (u - 2 / 3) ^ 2 / u := by
    field_simp
    ring
  rw [he, le_div_iff₀ hu]
  exact mul_le_of_le_one_right (sq_nonneg _) hu'

theorem tr_two_le_inverse {v : κ → ℝ} (hlo : ∀ k, 0 < v k + 2 / 3)
    (hhi : ∀ k, v k + 2 / 3 ≤ 1) :
    trPower v 2 ≤ 4 / 9 * inverseEnergy v := by
  rw [trPower, inverseEnergy, Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  simpa only [add_sub_cancel_right] using centered_square_le (hlo k) (hhi k)

/-- The summed left side of (det-test) recovers exactly three times the fourth trace. -/
theorem test_trace {A : κ → ι → ℝ} {v : κ → ℝ} {x : ι → ℝ}
    (hrow : ∀ k, ∑ i, A k i ^ 2 = 1)
    (hdiag : ∀ k, ∑ i, weight x i * A k i ^ 2 = v k + 2 / 3) :
    ∑ i, (1 - 3 * x i ^ 2) * test A v i = 3 * trPower v 4 := by
  simp only [test, kernel_diag, trPower, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  calc
    _ = v k ^ 3 * (3 * (∑ i, weight x i * A k i ^ 2) - 2 * (∑ i, A k i ^ 2)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold weight
      ring
    _ = _ := by rw [hdiag k, hrow k]; ring

omit [Fintype ι] in
/-- The squared diagonal of P₃ is controlled column by column. -/
theorem test_sq_le (A : κ → ι → ℝ) (v : κ → ℝ) (i : ι) :
    test A v i ^ 2 ≤ rho A i * (∑ k, v k ^ 6 * A k i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun k => A k i)
    (fun k => v k ^ 3 * A k i)
  have h1 (k : κ) : A k i * (v k ^ 3 * A k i) = v k ^ 3 * A k i ^ 2 := by ring
  have h2 (k : κ) : (v k ^ 3 * A k i) ^ 2 = v k ^ 6 * A k i ^ 2 := by ring
  simpa only [h1, h2, test, kernel_diag, rho] using h

theorem test_sq_sum_le {A : κ → ι → ℝ} {v : κ → ℝ} {m : ℝ}
    (hrow : ∀ k, ∑ i, A k i ^ 2 = 1) (hrho : ∀ i, rho A i ≤ m)
    (hv : ∀ k, |v k| ≤ 1) (hm : 0 ≤ m) :
    ∑ i, test A v i ^ 2 ≤ m * trPower v 4 := by
  calc
    _ ≤ ∑ i, m * (∑ k, v k ^ 6 * A k i ^ 2) := by
      refine sum_le_sum fun i _ => (test_sq_le A v i).trans ?_
      exact mul_le_mul_of_nonneg_right (hrho i) (sum_nonneg fun _ _ => by positivity)
    _ = m * trPower v 6 := by
      rw [← Finset.mul_sum, sum_comm]
      simp only [← Finset.mul_sum, hrow, mul_one, trPower]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) hm
      have h : v k ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hv k) 2
      have he : v k ^ 6 = v k ^ 4 * v k ^ 2 := by ring
      rw [he]
      exact mul_le_of_le_one_right (by positivity) h

/-- Pointwise Young inequality. This performs the absorption before
integration, and also covers m = 0. -/
theorem forcing_le {A : κ → ι → ℝ} {v : κ → ℝ} {m : ℝ} (e : ι → ℝ)
    (hrow : ∀ k, ∑ i, A k i ^ 2 = 1) (hrho : ∀ i, rho A i ≤ m)
    (hv : ∀ k, |v k| ≤ 1) (hm : 0 ≤ m) :
    ∑ i, e i * test A v i ≤ m / 4 * (∑ i, e i ^ 2) + trPower v 4 := by
  have h := (Finset.sum_mul_sq_le_sq_mul_sq univ e (test A v)).trans
    (mul_le_mul_of_nonneg_left (test_sq_sum_le hrow hrho hv hm)
      (sum_nonneg fun _ _ => sq_nonneg _))
  have hp : 0 ≤ trPower v 4 := sum_nonneg fun _ _ => by positivity
  have he : 0 ≤ m / 4 * (∑ i, e i ^ 2) := by positivity
  apply le_of_sq_le_sq _ (add_nonneg he hp)
  nlinarith only [h, sq_nonneg (m / 4 * (∑ i, e i ^ 2) - trPower v 4)]

/-! ## The error in (det-test) -/

def quad (B : ι → ι → ℝ) (y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, B i j * y i * y j

def action (B : ι → ι → ℝ) (y : ι → ℝ) (i : ι) : ℝ := ∑ j, B i j * y j

def invWeight (x l : ι → ℝ) : ℝ := ∑ i, weight x i * l i ^ 2

/-- e' in the paper, with r = B L x. -/
def err (B : ι → ι → ℝ) (x l : ι → ℝ) (i : ι) : ℝ :=
  weight x i ^ 2 * l i - 2 * action B (fun j => l j * x j) i * x i

theorem quad_le_sq {B : ι → ι → ℝ} {x : ι → ℝ}
    (hB : ∀ y, quad B y ≤ ∑ i, weight x i * y i ^ 2) (y : ι → ℝ) :
    quad B y ≤ ∑ i, y i ^ 2 := by
  refine (hB y).trans (sum_le_sum fun i _ => ?_)
  exact mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (sq_nonneg _))

theorem quad_sub {B : ι → ι → ℝ} (hs : ∀ i j, B i j = B j i) (y z : ι → ℝ) :
    quad B (fun i => y i - z i) =
      quad B y + quad B z - 2 * ∑ i, z i * action B y i := by
  have hex (i j : ι) : B i j * (y i - z i) * (y j - z j) =
      B i j * y i * y j + B i j * z i * z j - z i * (B i j * y j) - z j * (B j i * y i) := by
    rw [hs i j]; ring
  have he : (∑ i, ∑ j, z j * (B j i * y i)) = ∑ i, ∑ j, z i * (B i j * y j) := sum_comm
  simp only [quad, hex, sum_sub_distrib, sum_add_distrib, action, Finset.mul_sum]
  rw [he]
  simp only [← Finset.mul_sum]
  ring

/-- A positive contraction obeys ‖B y‖² ≤ ⟨y, B y⟩ by testing positivity
on y - B y. -/
theorem action_sq_le {B : ι → ι → ℝ} (hs : ∀ i j, B i j = B j i)
    (hpos : ∀ y, 0 ≤ quad B y) (hcon : ∀ y, quad B y ≤ ∑ i, y i ^ 2) (y : ι → ℝ) :
    ∑ i, action B y i ^ 2 ≤ quad B y := by
  have h := hpos (fun i => y i - action B y i)
  rw [quad_sub hs y (action B y)] at h
  simp only [← sq] at h
  linarith only [h, hcon (action B y)]

omit [Fintype ι] in
theorem weight_nonneg {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) (i : ι) :
    0 ≤ weight x i := by
  have h : x i ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
  exact sub_nonneg.mpr h

theorem drift_sq_le {B : ι → ι → ℝ} {x : ι → ℝ}
    (hs : ∀ i j, B i j = B j i) (hpos : ∀ y, 0 ≤ quad B y)
    (hB : ∀ y, quad B y ≤ ∑ i, weight x i * y i ^ 2)
    (hx : ∀ i, |x i| ≤ 1) (l : ι → ℝ) :
    ∑ i, action B (fun j => l j * x j) i ^ 2 ≤ invWeight x l := by
  refine (action_sq_le hs hpos (quad_le_sq hB) _).trans ((hB _).trans ?_)
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg hx i)
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (sub_nonneg.mp (weight_nonneg hx i))

theorem err_sq_sum_le {B : ι → ι → ℝ} {x : ι → ℝ}
    (hs : ∀ i j, B i j = B j i) (hpos : ∀ y, 0 ≤ quad B y)
    (hB : ∀ y, quad B y ≤ ∑ i, weight x i * y i ^ 2)
    (hx : ∀ i, |x i| ≤ 1) (l : ι → ℝ) :
    ∑ i, err B x l i ^ 2 ≤ 10 * invWeight x l := by
  let r := action B (fun j => l j * x j)
  calc
    _ ≤ 2 * invWeight x l + 8 * ∑ i, r i ^ 2 := by
      rw [invWeight, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have hw := weight_nonneg hx i
      have hw' : weight x i ≤ 1 := sub_le_self _ (sq_nonneg _)
      have hpow : weight x i ^ 4 ≤ weight x i := by
        rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ]
        exact mul_le_of_le_one_left hw (pow_le_one₀ hw hw')
      have hl := mul_le_mul_of_nonneg_right hpow (sq_nonneg (l i))
      have hr := mul_le_mul_of_nonneg_left (sub_nonneg.mp hw) (sq_nonneg (r i))
      change (weight x i ^ 2 * l i - 2 * r i * x i) ^ 2 ≤ _
      linarith only [hl, hr, sq_nonneg (weight x i ^ 2 * l i + 2 * r i * x i)]
    _ ≤ _ := by
      have h : ∑ i, r i ^ 2 ≤ invWeight x l := drift_sq_le hs hpos hB hx l
      linarith

/-! ## The three quadratic forms from differentiating the test -/

/-- The quadratic form of B ∘ Pₚ ∘ P_q at x. -/
def schur (B : ι → ι → ℝ) (x : ι → ℝ) (A : κ → ι → ℝ) (v : κ → ℝ) (p q : ℕ) : ℝ :=
  ∑ i, ∑ j, B i j * x i * x j * (kernel A v p i j * kernel A v q i j)

private theorem swap_sums (f : ι → ι → κ → κ → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  calc
    _ = ∑ i, ∑ k, ∑ j, ∑ l, f i j k l := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ k, ∑ i, ∑ j, ∑ l, f i j k l := sum_comm
    _ = ∑ k, ∑ i, ∑ l, ∑ j, f i j k l :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

/-- Expanding in the eigenbasis reduces the Schur comparison to positivity
of B evaluated on the vectors (xᵢ Aₖᵢ Aₗᵢ)ᵢ. -/
theorem schur_eq (B : ι → ι → ℝ) (x : ι → ℝ) (A : κ → ι → ℝ) (v : κ → ℝ) (p q : ℕ) :
    schur B x A v p q = ∑ k, ∑ l, v k ^ p * v l ^ q *
      quad B (fun i => x i * A k i * A l i) := by
  simp only [schur, kernel, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, quad]
  rw [swap_sums]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem schur_comm (B : ι → ι → ℝ) (x : ι → ℝ) (A : κ → ι → ℝ) (v : κ → ℝ) (p q : ℕ) :
    schur B x A v p q = schur B x A v q p := by
  unfold schur
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm (kernel A v p i j)]

/-- The signed (1,1) form is bounded in absolute value by the (0,2) form.
In eigenvalue coordinates the key inequality is 2|vₖ vₗ| ≤ vₖ² + vₗ². -/
theorem schur_eleven_le {B : ι → ι → ℝ} (hpos : ∀ y, 0 ≤ quad B y)
    (x : ι → ℝ) (A : κ → ι → ℝ) (v : κ → ℝ) :
    |schur B x A v 1 1| ≤ schur B x A v 0 2 := by
  suffices h : |schur B x A v 1 1| ≤
      (schur B x A v 2 0 + schur B x A v 0 2) / 2 by
    rw [schur_comm B x A v 2 0] at h
    linarith
  simp only [schur_eq, pow_zero, pow_one, one_mul, mul_one, ← sum_add_distrib, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  have hp := hpos (fun i => x i * A k i * A l i)
  rw [abs_mul, abs_of_nonneg hp, abs_mul]
  have h : |v k| * |v l| ≤ (v k ^ 2 + v l ^ 2) / 2 := by
    nlinarith [sq_nonneg (|v k| - |v l|), sq_abs (v k), sq_abs (v l)]
  exact (mul_le_mul_of_nonneg_right h hp).trans_eq (by ring)

/-- Bounding B by the identity collapses the other two quadratic forms
to a sum of leverages times the diagonal of P₂. -/
theorem schur_zero_two_le {B : ι → ι → ℝ} {x : ι → ℝ} {A : κ → ι → ℝ} {m : ℝ}
    (hcon : ∀ y, quad B y ≤ ∑ i, y i ^ 2) (hx : ∀ i, |x i| ≤ 1)
    (hrow : ∀ k, ∑ i, A k i ^ 2 = 1) (hrho : ∀ i, rho A i ≤ m)
    (v : κ → ℝ) :
    schur B x A v 0 2 ≤ m * trPower v 2 := by
  rw [schur_comm, schur_eq]
  simp only [pow_zero, mul_one, trPower, Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  calc
    _ ≤ ∑ l, v k ^ 2 * ∑ i, (x i * A k i * A l i) ^ 2 :=
      sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hcon _) (sq_nonneg _)
    _ = v k ^ 2 * ∑ i, (x i * A k i) ^ 2 * rho A i := by
      rw [← Finset.mul_sum, sum_comm]
      simp only [mul_pow, rho, Finset.mul_sum]
    _ ≤ v k ^ 2 * ∑ i, A k i ^ 2 * m := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (sq_nonneg _)
      rw [mul_pow]
      exact mul_le_mul
        (mul_le_of_le_one_left (sq_nonneg _) (sub_nonneg.mp (weight_nonneg hx i)))
        (hrho i) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, hrow, one_mul, mul_comm]

/-- The partial derivative of gᵢ with respect to coordinate j. -/
def slope (A : κ → ι → ℝ) (v : κ → ℝ) (x : ι → ℝ) (i j : ι) : ℝ :=
  -2 * x j * (kernel A v 0 i j * kernel A v 2 i j +
              kernel A v 1 i j * kernel A v 1 i j +
              kernel A v 2 i j * kernel A v 0 i j)

/-- The differentiated contribution, including the minus sign in (det-test). -/
def differentiated (B : ι → ι → ℝ) (x : ι → ℝ) (A : κ → ι → ℝ) (v : κ → ℝ) : ℝ :=
  -∑ i, x i * ∑ j, B i j * slope A v x i j

theorem differentiated_eq (B : ι → ι → ℝ) (x : ι → ℝ) (A : κ → ι → ℝ) (v : κ → ℝ) :
    differentiated B x A v = 2 *
      (schur B x A v 0 2 + schur B x A v 1 1 + schur B x A v 2 0) := by
  simp only [differentiated, slope, schur, ← sum_add_distrib, Finset.mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem abs_differentiated_le {B : ι → ι → ℝ} {x : ι → ℝ} {A : κ → ι → ℝ} {m : ℝ}
    (hpos : ∀ y, 0 ≤ quad B y) (hcon : ∀ y, quad B y ≤ ∑ i, y i ^ 2)
    (hx : ∀ i, |x i| ≤ 1)
    (hrow : ∀ k, ∑ i, A k i ^ 2 = 1) (hrho : ∀ i, rho A i ≤ m)
    (v : κ → ℝ) :
    |differentiated B x A v| ≤ 6 * m * trPower v 2 := by
  rw [differentiated_eq, schur_comm B x A v 2 0]
  have h := abs_le.mp (schur_eleven_le hpos x A v)
  have h' := schur_zero_two_le hcon hx hrow hrho v
  exact abs_le.mpr ⟨by linarith only [h.1, h.2, h'], by linarith only [h.2, h']⟩

/-! ## Absorption, pointwise up to the divergence term -/

/-- The integrand with mean zero in (det-test) for the i-th coordinate. -/
def defect (B : ι → ι → ℝ) (x l : ι → ℝ) (A : κ → ι → ℝ) (v : κ → ℝ) (i : ι) : ℝ :=
  (1 - 3 * x i ^ 2) * test A v i - err B x l i * test A v i +
    x i * ∑ j, B i j * slope A v x i j

theorem defect_sum {A : κ → ι → ℝ} {v : κ → ℝ} {x : ι → ℝ}
    (hrow : ∀ k, ∑ i, A k i ^ 2 = 1)
    (hdiag : ∀ k, ∑ i, weight x i * A k i ^ 2 = v k + 2 / 3)
    (B : ι → ι → ℝ) (l : ι → ℝ) :
    ∑ i, defect B x l A v i = 3 * trPower v 4 -
      (∑ i, err B x l i * test A v i) - differentiated B x A v := by
  unfold defect differentiated
  rw [sum_add_distrib, sum_sub_distrib, test_trace hrow hdiag, sub_neg_eq_add]

/-- No concentration estimate is needed for the differentiated test.
The whole error is paid for by the two inverse energies M and J. -/
theorem fourth_pointwise {A : κ → ι → ℝ} {v : κ → ℝ} {x : ι → ℝ}
    {B : ι → ι → ℝ} {m : ℝ}
    (hm : 0 ≤ m)
    (hrow : ∀ k, ∑ i, A k i ^ 2 = 1) (hrho : ∀ i, rho A i ≤ m)
    (hdiag : ∀ k, ∑ i, weight x i * A k i ^ 2 = v k + 2 / 3)
    (hlo : ∀ k, 0 < v k + 2 / 3)
    (hx : ∀ i, |x i| ≤ 1)
    (hs : ∀ i j, B i j = B j i) (hpos : ∀ y, 0 ≤ quad B y)
    (hB : ∀ y, quad B y ≤ ∑ i, weight x i * y i ^ 2) (l : ι → ℝ) :
    2 * trPower v 4 ≤ (∑ i, defect B x l A v i) +
      m * (5 / 2 * invWeight x l + 8 / 3 * inverseEnergy v) := by
  have hhi := eigenvalue_le_one hrow hdiag
  have hv : ∀ k, |v k| ≤ 1 := fun k => abs_le.mpr
    ⟨by linarith [hlo k], by linarith [hhi k]⟩
  have hf := forcing_le (err B x l) hrow hrho hv hm
  have he := mul_le_mul_of_nonneg_left (err_sq_sum_le hs hpos hB hx l) hm
  have hd := (le_abs_self _).trans
    (abs_differentiated_le hpos (quad_le_sq hB) hx hrow hrho v)
  have ht := mul_le_mul_of_nonneg_left (tr_two_le_inverse hlo hhi) hm
  rw [defect_sum hrow hdiag]
  linarith only [hf, he, hd, ht]

/-! ## Expectations -/

section Integration

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Ω → κ → ι → ℝ} {v : Ω → κ → ℝ}
    {x l : Ω → ι → ℝ} {B : Ω → ι → ι → ℝ}

/-- First inequality of (det-four) in terms of J. -/
theorem second_moment (hlo : ∀ᵐ ω ∂μ, ∀ k, 0 < v ω k + 2 / 3)
    (hhi : ∀ᵐ ω ∂μ, ∀ k, v ω k + 2 / 3 ≤ 1)
    (ht : Integrable (fun ω => trPower (v ω) 2) μ)
    (hj : Integrable (fun ω => inverseEnergy (v ω)) μ) :
    (∫ ω, trPower (v ω) 2 ∂μ) ≤ 4 / 9 * ∫ ω, inverseEnergy (v ω) ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae ht (hj.const_mul _)
  filter_upwards [hlo, hhi] with ω hl hu
  exact tr_two_le_inverse hl hu

private theorem integrate_fourth {T W J D : Ω → ℝ} {m : ℝ}
    (ht : Integrable T μ) (hw : Integrable W μ) (hj : Integrable J μ)
    (hd : Integrable D μ) (hz : (∫ ω, D ω ∂μ) = 0)
    (hb : ∀ᵐ ω ∂μ, 2 * T ω ≤ D ω + m * (5 / 2 * W ω + 8 / 3 * J ω)) :
    (∫ ω, T ω ∂μ) ≤ m * (5 / 4 * (∫ ω, W ω ∂μ) + 4 / 3 * (∫ ω, J ω ∂μ)) := by
  have hw' := hw.const_mul (5 / 2 : ℝ)
  have hj' := hj.const_mul (8 / 3 : ℝ)
  have hen := (hw'.add hj').const_mul m
  simp only [Pi.add_apply] at hen
  have h := integral_mono_ae (ht.const_mul (2 : ℝ)) (hd.add hen) hb
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hd hen, hz, integral_const_mul, integral_add hw' hj',
    integral_const_mul, integral_const_mul] at h
  linarith only [h]

/-- Second inequality of (det-four), with the explicit constants 5/4 and 4/3.
The only integration-by-parts input is (det-test) for each individual
cubic test. No measurable choice of a full eigenbasis is required. -/
theorem fourth_moment {m : ℝ} (hm : 0 ≤ m)
    (hrow : ∀ᵐ ω ∂μ, ∀ k, ∑ i, A ω k i ^ 2 = 1)
    (hrho : ∀ᵐ ω ∂μ, ∀ i, rho (A ω) i ≤ m)
    (hdiag : ∀ᵐ ω ∂μ, ∀ k, ∑ i, weight (x ω) i * A ω k i ^ 2 = v ω k + 2 / 3)
    (hlo : ∀ᵐ ω ∂μ, ∀ k, 0 < v ω k + 2 / 3)
    (hx : ∀ᵐ ω ∂μ, ∀ i, |x ω i| ≤ 1)
    (hs : ∀ᵐ ω ∂μ, ∀ i j, B ω i j = B ω j i)
    (hpos : ∀ᵐ ω ∂μ, ∀ y, 0 ≤ quad (B ω) y)
    (hB : ∀ᵐ ω ∂μ, ∀ y, quad (B ω) y ≤ ∑ i, weight (x ω) i * y i ^ 2)
    (ht : Integrable (fun ω => trPower (v ω) 4) μ)
    (hw : Integrable (fun ω => invWeight (x ω) (l ω)) μ)
    (hj : Integrable (fun ω => inverseEnergy (v ω)) μ)
    (hd : ∀ i, Integrable (fun ω => defect (B ω) (x ω) (l ω) (A ω) (v ω) i) μ)
    (hibp : ∀ i, (∫ ω, defect (B ω) (x ω) (l ω) (A ω) (v ω) i ∂μ) = 0) :
    (∫ ω, trPower (v ω) 4 ∂μ) ≤ m *
      (5 / 4 * (∫ ω, invWeight (x ω) (l ω) ∂μ) +
       4 / 3 * (∫ ω, inverseEnergy (v ω) ∂μ)) := by
  let d (i : ι) (ω : Ω) := defect (B ω) (x ω) (l ω) (A ω) (v ω) i
  have hd' : ∀ i ∈ univ, Integrable (d i) μ := fun i _ => hd i
  have hsum := integrable_finsetSum univ hd'
  have hz : (∫ ω, ∑ i, d i ω ∂μ) = 0 := by
    rw [integral_finsetSum univ hd']
    exact sum_eq_zero fun i _ => hibp i
  apply integrate_fourth ht hw hj hsum hz
  filter_upwards [hrow, hrho, hdiag, hlo, hx, hs, hpos, hB]
    with ω h1 h2 h3 h4 h5 h6 h7 h8
  exact fourth_pointwise hm h1 h2 h3 h4 h5 h6 h7 h8 (l ω)

end Integration

/-! ## Differentiating the rank-one update

Fix the eigenbasis at x. Replacing xⱼ by t changes V to
diag(v) + (xⱼ² - t²) aⱼ aⱼᵀ. Differentiation never varies the basis.
-/

section Derivative

omit [Fintype ι]

/-- The p-th power of the updated operator applied to aᵢ. -/
def shiftedPower (A : κ → ι → ℝ) (v : κ → ℝ) (i j : ι) (c : ℝ) :
    ℕ → ℝ → κ → ℝ
  | 0 => fun _ k => A k i
  | n + 1 => fun t k => v k * shiftedPower A v i j c n t k +
      (c ^ 2 - t ^ 2) * A k j * ∑ r, A r j * shiftedPower A v i j c n t r

theorem shiftedPower_center (A : κ → ι → ℝ) (v : κ → ℝ) (i j : ι) (c : ℝ)
    (n : ℕ) (k : κ) :
    shiftedPower A v i j c n c k = v k ^ n * A k i := by
  induction n with
  | zero => simp [shiftedPower]
  | succ n ih =>
    simp only [shiftedPower, ih, sub_self, zero_mul, add_zero, pow_succ]
    ring

private def powerSlope (A : κ → ι → ℝ) (v : κ → ℝ) (i j : ι) (c : ℝ) : ℕ → κ → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun k => v k * powerSlope A v i j c n k +
      (-2 * c) * A k j * kernel A v n i j

private theorem shiftedPower_deriv (A : κ → ι → ℝ) (v : κ → ℝ) (i j : ι) (c : ℝ)
    (n : ℕ) (k : κ) :
    HasDerivAt (fun t => shiftedPower A v i j c n t k) (powerSlope A v i j c n k) c := by
  induction n generalizing k with
  | zero => simpa [shiftedPower, powerSlope] using hasDerivAt_const c (A k i)
  | succ n ih =>
    have hsum : HasDerivAt (fun t => ∑ r, A r j * shiftedPower A v i j c n t r)
        (∑ r, A r j * powerSlope A v i j c n r) c :=
      .fun_sum fun r _ => (ih r).const_mul _
    have hs : (∑ r, A r j * shiftedPower A v i j c n c r) = kernel A v n i j := by
      refine sum_congr rfl fun r _ => ?_
      rw [shiftedPower_center]
      ring
    have ht := ((hasDerivAt_pow 2 c).const_sub (c ^ 2)).mul_const (A k j)
    have h := ((ih k).const_mul (v k)).add (ht.mul hsum)
    simp only [shiftedPower, powerSlope]
    convert h using 1
    rw [hs]
    norm_num

/-- The i-th cubic test along the j-th coordinate line. -/
def testPath (A : κ → ι → ℝ) (v : κ → ℝ) (x : ι → ℝ) (i j : ι) (t : ℝ) : ℝ :=
  ∑ k, A k i * shiftedPower A v i j (x j) 3 t k

theorem testPath_center (A : κ → ι → ℝ) (v : κ → ℝ) (x : ι → ℝ) (i j : ι) :
    testPath A v x i j (x j) = test A v i := by
  refine sum_congr rfl fun k _ => ?_
  rw [shiftedPower_center]
  ring

theorem testPath_deriv (A : κ → ι → ℝ) (v : κ → ℝ) (x : ι → ℝ) (i j : ι) :
    HasDerivAt (testPath A v x i j) (slope A v x i j) (x j) := by
  have h : HasDerivAt (testPath A v x i j)
      (∑ k, A k i * powerSlope A v i j (x j) 3 k) (x j) :=
    .fun_sum fun k _ => (shiftedPower_deriv A v i j (x j) 3 k).const_mul _
  have hex (p q : ℕ) : kernel A v p i j * kernel A v q i j =
      ∑ k, (v k ^ p * (A k i * A k j)) * kernel A v q i j := by
    rw [← sum_mul]
    rfl
  convert h using 1
  simp only [slope, hex, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [powerSlope]
  ring

end Derivative

/-! ## Divergence and cutoff flux for the vector field with entries xᵢ gᵢ -/

section Field

variable [DecidableEq ι]

/-- The j-th partial derivative of the i-th entry of the test field. -/
def fieldPartial (A : κ → ι → ℝ) (v : κ → ℝ) (x : ι → ℝ) (i j : ι) : ℝ :=
  (if j = i then test A v i else 0) + x i * slope A v x i j

omit [Fintype ι] in
theorem fieldPartial_deriv (A : κ → ι → ℝ) (v : κ → ℝ) (x : ι → ℝ) (i j : ι) :
    HasDerivAt (fun t => (if j = i then t else x i) * testPath A v x i j t)
      (fieldPartial A v x i j) (x j) := by
  by_cases he : j = i
  · subst j
    simpa [fieldPartial, testPath_center] using
      (hasDerivAt_id' (x i)).fun_mul (testPath_deriv A v x i i)
  · simpa [fieldPartial, he] using (testPath_deriv A v x i j).const_mul (x i)

/-- Formula (div) specialized to the vector of cubic tests. -/
def divergence (B : ι → ι → ℝ) (x l : ι → ℝ) (A : κ → ι → ℝ) (v : κ → ℝ) : ℝ :=
  ∑ i, ((-2 * x i + 2 * action B (fun j => l j * x j) i) * (x i * test A v i) +
    ∑ j, B j i * fieldPartial A v x i j)

theorem divergence_eq_sum {B : ι → ι → ℝ} {x l : ι → ℝ}
    (hs : ∀ i j, B i j = B j i)
    (hb : ∀ i, B i i = weight x i - weight x i ^ 2 * l i)
    (A : κ → ι → ℝ) (v : κ → ℝ) :
    divergence B x l A v = ∑ i, defect B x l A v i := by
  unfold divergence
  refine sum_congr rfl fun i _ => ?_
  have h : (∑ j, B j i * fieldPartial A v x i j) =
      B i i * test A v i + x i * ∑ j, B i j * slope A v x i j := by
    simp only [fieldPartial, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq',
      mem_univ, ite_true, Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [hs j i]
    ring
  rw [h, hb i]
  unfold defect err weight
  ring

end Field

/-- The factor multiplying the derivative of the cutoff. -/
def flux (B : ι → ι → ℝ) (x l : ι → ℝ) (A : κ → ι → ℝ) (v : κ → ℝ) : ℝ :=
  ∑ i, (l i * x i) * action B (fun j => x j * test A v j) i

theorem flux_eq {B : ι → ι → ℝ} (hs : ∀ i j, B i j = B j i)
    (x l : ι → ℝ) (A : κ → ι → ℝ) (v : κ → ℝ) :
    flux B x l A v =
      ∑ i, (action B (fun j => l j * x j) i * x i) * test A v i := by
  simp only [flux, action, Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hs i j]
  ring

theorem abs_forcing_le {A : κ → ι → ℝ} {v : κ → ℝ} {m : ℝ} (e : ι → ℝ)
    (hrow : ∀ k, ∑ i, A k i ^ 2 = 1) (hrho : ∀ i, rho A i ≤ m)
    (hv : ∀ k, |v k| ≤ 1) (hm : 0 ≤ m) :
    |∑ i, e i * test A v i| ≤ m / 4 * (∑ i, e i ^ 2) + trPower v 4 := by
  have h := forcing_le (fun i => -e i) hrow hrho hv hm
  simp only [neg_sq, neg_mul, sum_neg_distrib] at h
  exact abs_le.mpr ⟨neg_le.mp h, forcing_le e hrow hrho hv hm⟩

theorem abs_flux_le {A : κ → ι → ℝ} {v : κ → ℝ} {x : ι → ℝ} {B : ι → ι → ℝ} {m : ℝ}
    (hm : 0 ≤ m) (hrow : ∀ k, ∑ i, A k i ^ 2 = 1) (hrho : ∀ i, rho A i ≤ m)
    (hv : ∀ k, |v k| ≤ 1) (hx : ∀ i, |x i| ≤ 1)
    (hs : ∀ i j, B i j = B j i) (hpos : ∀ y, 0 ≤ quad B y)
    (hB : ∀ y, quad B y ≤ ∑ i, weight x i * y i ^ 2) (l : ι → ℝ) :
    |flux B x l A v| ≤ m / 4 * invWeight x l + trPower v 4 := by
  rw [flux_eq hs]
  refine (abs_forcing_le (fun i => action B (fun j => l j * x j) i * x i)
    hrow hrho hv hm).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
  refine le_trans (sum_le_sum fun i _ => ?_) (drift_sq_le hs hpos hB hx l)
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (sub_nonneg.mp (weight_nonneg hx i))

theorem abs_divergence_le [DecidableEq ι] {A : κ → ι → ℝ} {v : κ → ℝ}
    {x l : ι → ℝ} {B : ι → ι → ℝ} {m : ℝ}
    (hm : 0 ≤ m) (hrow : ∀ k, ∑ i, A k i ^ 2 = 1) (hrho : ∀ i, rho A i ≤ m)
    (hdiag : ∀ k, ∑ i, weight x i * A k i ^ 2 = v k + 2 / 3)
    (hlo : ∀ k, 0 < v k + 2 / 3) (hx : ∀ i, |x i| ≤ 1)
    (hs : ∀ i j, B i j = B j i) (hpos : ∀ y, 0 ≤ quad B y)
    (hB : ∀ y, quad B y ≤ ∑ i, weight x i * y i ^ 2)
    (hb : ∀ i, B i i = weight x i - weight x i ^ 2 * l i) :
    |divergence B x l A v| ≤ 4 * trPower v 4 +
      m * (5 / 2 * invWeight x l + 8 / 3 * inverseEnergy v) := by
  have hhi := eigenvalue_le_one hrow hdiag
  have hv : ∀ k, |v k| ≤ 1 := fun k => abs_le.mpr
    ⟨by linarith [hlo k], by linarith [hhi k]⟩
  have hf := abs_le.mp (abs_forcing_le (err B x l) hrow hrho hv hm)
  have he := mul_le_mul_of_nonneg_left (err_sq_sum_le hs hpos hB hx l) hm
  have hd := abs_le.mp (abs_differentiated_le hpos (quad_le_sq hB) hx hrow hrho v)
  have ht := mul_le_mul_of_nonneg_left (tr_two_le_inverse hlo hhi) hm
  have h4 : 0 ≤ trPower v 4 := sum_nonneg fun _ _ => by positivity
  rw [divergence_eq_sum hs hb, defect_sum hrow hdiag]
  exact abs_le.mpr ⟨by linarith only [hf.2, he, hd.2, ht, h4],
    by linarith only [hf.1, he, hd.1, ht]⟩

/-! ## Removal of the determinant cutoff -/

open Filter Topology

section Cutoff

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem limit_cutoff {f : Ω → ℝ} {χ : ℕ → Ω → ℝ} {C b : ℝ}
    (hf : Integrable f μ) (hχ : ∀ n, AEStronglyMeasurable (χ n) μ)
    (hbound : ∀ n, ∀ᵐ ω ∂μ, |χ n ω| ≤ C)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => χ n ω) atTop (𝓝 b)) :
    Tendsto (fun n => ∫ ω, χ n ω * f ω ∂μ) atTop (𝓝 (b * ∫ ω, f ω ∂μ)) := by
  rw [← integral_const_mul]
  refine tendsto_integral_of_dominated_convergence (fun ω => C * ‖f ω‖)
    (fun n => (hχ n).mul hf.aestronglyMeasurable) (hf.norm.const_mul C) ?_ ?_
  · intro n
    filter_upwards [hbound n] with ω h
    rw [norm_mul, Real.norm_eq_abs (χ n ω)]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  · filter_upwards [hlim] with ω h
    exact h.mul_const (f ω)

/-- From the cutoff identity (cut) to a mean-zero divergence. -/
theorem remove_cutoff {D F : Ω → ℝ} {χ χ' : ℕ → Ω → ℝ} {C : ℝ}
    (hd : Integrable D μ) (hf : Integrable F μ)
    (hχ : ∀ n, AEStronglyMeasurable (χ n) μ)
    (hχ' : ∀ n, AEStronglyMeasurable (χ' n) μ)
    (hbound : ∀ n, ∀ᵐ ω ∂μ, |χ n ω| ≤ 1)
    (hbound' : ∀ n, ∀ᵐ ω ∂μ, |χ' n ω| ≤ C)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => χ n ω) atTop (𝓝 1))
    (hlim' : ∀ᵐ ω ∂μ, Tendsto (fun n => χ' n ω) atTop (𝓝 0))
    (hcut : ∀ n, (∫ ω, χ n ω * D ω ∂μ) = 2 * ∫ ω, χ' n ω * F ω ∂μ) :
    (∫ ω, D ω ∂μ) = 0 := by
  have hdlim := limit_cutoff hd hχ hbound hlim
  have hflim := (limit_cutoff hf hχ' hbound' hlim').const_mul 2
  simp_rw [hcut] at hdlim
  simpa using tendsto_nhds_unique hdlim hflim

theorem tr_four_le_two {v : κ → ℝ} (hv : ∀ k, |v k| ≤ 1) :
    trPower v 4 ≤ trPower v 2 := by
  refine sum_le_sum fun k _ => ?_
  have h : v k ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (hv k) 2
  rw [show v k ^ 4 = v k ^ 2 * v k ^ 2 by ring]
  exact mul_le_of_le_one_right (sq_nonneg _) h

/-- A version starting at (cut). The trace, divergence, and flux need only
be measurable. Integrability of all three follows from M and J. -/
theorem fourth_moment_of_cutoff [DecidableEq ι]
    {A : Ω → κ → ι → ℝ} {v : Ω → κ → ℝ}
    {x l : Ω → ι → ℝ} {B : Ω → ι → ι → ℝ}
    {m C : ℝ} {χ χ' : ℕ → Ω → ℝ}
    (hm : 0 ≤ m)
    (hrow : ∀ᵐ ω ∂μ, ∀ k, ∑ i, A ω k i ^ 2 = 1)
    (hrho : ∀ᵐ ω ∂μ, ∀ i, rho (A ω) i ≤ m)
    (hdiag : ∀ᵐ ω ∂μ, ∀ k, ∑ i, weight (x ω) i * A ω k i ^ 2 = v ω k + 2 / 3)
    (hlo : ∀ᵐ ω ∂μ, ∀ k, 0 < v ω k + 2 / 3)
    (hx : ∀ᵐ ω ∂μ, ∀ i, |x ω i| ≤ 1)
    (hs : ∀ᵐ ω ∂μ, ∀ i j, B ω i j = B ω j i)
    (hpos : ∀ᵐ ω ∂μ, ∀ y, 0 ≤ quad (B ω) y)
    (hB : ∀ᵐ ω ∂μ, ∀ y, quad (B ω) y ≤ ∑ i, weight (x ω) i * y i ^ 2)
    (hb : ∀ᵐ ω ∂μ, ∀ i, B ω i i = weight (x ω) i - weight (x ω) i ^ 2 * l ω i)
    (hw : Integrable (fun ω => invWeight (x ω) (l ω)) μ)
    (hj : Integrable (fun ω => inverseEnergy (v ω)) μ)
    (ht : AEStronglyMeasurable (fun ω => trPower (v ω) 4) μ)
    (hd : AEStronglyMeasurable (fun ω => divergence (B ω) (x ω) (l ω) (A ω) (v ω)) μ)
    (hf : AEStronglyMeasurable (fun ω => flux (B ω) (x ω) (l ω) (A ω) (v ω)) μ)
    (hχ : ∀ n, AEStronglyMeasurable (χ n) μ)
    (hχ' : ∀ n, AEStronglyMeasurable (χ' n) μ)
    (hbound : ∀ n, ∀ᵐ ω ∂μ, |χ n ω| ≤ 1)
    (hbound' : ∀ n, ∀ᵐ ω ∂μ, |χ' n ω| ≤ C)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => χ n ω) atTop (𝓝 1))
    (hlim' : ∀ᵐ ω ∂μ, Tendsto (fun n => χ' n ω) atTop (𝓝 0))
    (hcut : ∀ n, (∫ ω, χ n ω * divergence (B ω) (x ω) (l ω) (A ω) (v ω) ∂μ) =
      2 * ∫ ω, χ' n ω * flux (B ω) (x ω) (l ω) (A ω) (v ω) ∂μ) :
    (∫ ω, trPower (v ω) 4 ∂μ) ≤ m *
      (5 / 4 * (∫ ω, invWeight (x ω) (l ω) ∂μ) +
       4 / 3 * (∫ ω, inverseEnergy (v ω) ∂μ)) := by
  have hhi : ∀ᵐ ω ∂μ, ∀ k, v ω k + 2 / 3 ≤ 1 := by
    filter_upwards [hrow, hdiag] with ω hr he
    exact eigenvalue_le_one hr he
  have hv : ∀ᵐ ω ∂μ, ∀ k, |v ω k| ≤ 1 := by
    filter_upwards [hlo, hhi] with ω h1 h2
    exact fun k => abs_le.mpr ⟨by linarith [h1 k], by linarith [h2 k]⟩
  have hit : Integrable (fun ω => trPower (v ω) 4) μ := by
    apply (hj.const_mul (4 / 9 : ℝ)).mono' ht
    filter_upwards [hlo, hhi, hv] with ω hl hu ha
    have hp : 0 ≤ trPower (v ω) 4 := sum_nonneg fun _ _ => by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hp]
    exact (tr_four_le_two ha).trans (tr_two_le_inverse hl hu)
  have hid : Integrable (fun ω => divergence (B ω) (x ω) (l ω) (A ω) (v ω)) μ := by
    have h := (hit.const_mul (4 : ℝ)).add
      (((hw.const_mul (5 / 2 : ℝ)).add (hj.const_mul (8 / 3 : ℝ))).const_mul m)
    apply h.mono' hd
    filter_upwards [hrow, hrho, hdiag, hlo, hx, hs, hpos, hB, hb]
      with ω h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [Real.norm_eq_abs]
    exact abs_divergence_le hm h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hif : Integrable (fun ω => flux (B ω) (x ω) (l ω) (A ω) (v ω)) μ := by
    apply ((hw.const_mul (m / 4)).add hit).mono' hf
    filter_upwards [hrow, hrho, hv, hx, hs, hpos, hB] with ω h1 h2 h3 h4 h5 h6 h7
    rw [Real.norm_eq_abs]
    exact abs_flux_le hm h1 h2 h3 h4 h5 h6 h7 (l ω)
  have hz := remove_cutoff hid hif hχ hχ' hbound hbound' hlim hlim' hcut
  apply integrate_fourth hit hw hj hid hz
  filter_upwards [hrow, hrho, hdiag, hlo, hx, hs, hpos, hB, hb]
    with ω h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [divergence_eq_sum h6 h9]
  exact fourth_pointwise hm h1 h2 h3 h4 h5 h6 h7 h8 (l ω)

end Cutoff

/-- Substitute the inverse lemma bounds. Here M and J denote the integrals
of invWeight and inverseEnergy, respectively. -/
theorem fourth_of_inverse {F M J m a δ : ℝ}
    (hm : 0 ≤ m) (hδ : 0 ≤ δ)
    (hM : √M ≤ a * √δ) (hJ : J ≤ 2 * (a + 1 / 2) ^ 2 * δ)
    (hF : F ≤ m * (5 / 4 * M + 4 / 3 * J)) :
    F ≤ (5 / 4 * a ^ 2 + 8 / 3 * (a + 1 / 2) ^ 2) * m * δ := by
  have hM' : M ≤ a ^ 2 * δ := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg M) hM 2
    rw [mul_pow, Real.sq_sqrt hδ] at h
    by_cases h0 : 0 ≤ M
    · rwa [Real.sq_sqrt h0] at h
    · exact (le_of_not_ge h0).trans (by positivity)
  exact hF.trans (by linarith only [mul_le_mul_of_nonneg_left hM' hm,
    mul_le_mul_of_nonneg_left hJ hm])

/-! ## B from its defining formula

The following finite identities discharge symmetry, positivity, domination
by W and the diagonal formula using the weighted orthogonality of the rows.
-/

section Gram

variable [DecidableEq ι]

def gramL (A : κ → ι → ℝ) (v : κ → ℝ) (i : ι) : ℝ :=
  ∑ k, (v k + 2 / 3)⁻¹ * (A k i * A k i)

/-- B = W - W Aᵀ U⁻¹ A W in an eigenbasis of U. -/
def gramB (A : κ → ι → ℝ) (v : κ → ℝ) (x : ι → ℝ) (i j : ι) : ℝ :=
  (if i = j then weight x i else 0) -
    weight x i * weight x j * ∑ k, (v k + 2 / 3)⁻¹ * (A k i * A k j)

omit [Fintype ι] in
theorem gramB_diag (A : κ → ι → ℝ) (v : κ → ℝ) (x : ι → ℝ) (i : ι) :
    gramB A v x i i = weight x i - weight x i ^ 2 * gramL A v i := by
  simp only [gramB, gramL, ite_true, sq]

omit [Fintype ι] in
theorem gramB_symm (A : κ → ι → ℝ) (v : κ → ℝ) (x : ι → ℝ) (i j : ι) :
    gramB A v x i j = gramB A v x j i := by
  by_cases hij : i = j
  · subst j; rfl
  · simp only [gramB, ite_eq_right hij, ite_eq_right (Ne.symm hij), mul_comm (weight x i) (weight x j),
      mul_comm (A _ i) (A _ j)]

/-- Weighted coefficient of y along the k-th row of A. -/
def coeff (A : κ → ι → ℝ) (x y : ι → ℝ) (k : κ) : ℝ :=
  ∑ i, weight x i * y i * A k i

def synthesis (A : κ → ι → ℝ) (c : κ → ℝ) (i : ι) : ℝ := ∑ k, A k i * c k

theorem gramB_quad (A : κ → ι → ℝ) (v : κ → ℝ) (x y : ι → ℝ) :
    quad (gramB A v x) y = (∑ i, weight x i * y i ^ 2) -
      ∑ k, (v k + 2 / 3)⁻¹ * coeff A x y k ^ 2 := by
  simp only [quad, gramB, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ,
    ite_true]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    ring
  · simp only [Finset.mul_sum, Finset.sum_mul]
    calc
      _ = ∑ i, ∑ k, ∑ j, weight x i * weight x j *
            ((v k + 2 / 3)⁻¹ * (A k i * A k j)) * y i * y j :=
        sum_congr rfl fun i _ => sum_comm
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [coeff, sq, Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        ring

theorem gramB_le {v : κ → ℝ} (hlo : ∀ k, 0 < v k + 2 / 3)
    (A : κ → ι → ℝ) (x y : ι → ℝ) :
    quad (gramB A v x) y ≤ ∑ i, weight x i * y i ^ 2 := by
  rw [gramB_quad]
  exact sub_le_self _ (sum_nonneg fun k _ =>
    mul_nonneg (inv_nonneg.mpr (hlo k).le) (sq_nonneg _))

omit [DecidableEq ι] in
theorem synthesis_inner (A : κ → ι → ℝ) (x y : ι → ℝ) (c : κ → ℝ) :
    ∑ i, weight x i * y i * synthesis A c i = ∑ k, coeff A x y k * c k := by
  simp only [synthesis, coeff, Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable [DecidableEq κ]

omit [DecidableEq ι] [Fintype κ] in
theorem gram_diagonal {A : κ → ι → ℝ} {v : κ → ℝ} {x : ι → ℝ}
    (horth : ∀ k r, ∑ i, weight x i * (A k i * A r i) =
      if k = r then v k + 2 / 3 else 0) (k : κ) :
    ∑ i, weight x i * A k i ^ 2 = v k + 2 / 3 := by
  simpa only [sq, ite_true] using horth k k

omit [DecidableEq ι] in
theorem coeff_synthesis {A : κ → ι → ℝ} {v : κ → ℝ} {x : ι → ℝ}
    (horth : ∀ k r, ∑ i, weight x i * (A k i * A r i) =
      if k = r then v k + 2 / 3 else 0) (c : κ → ℝ) (k : κ) :
    coeff A x (synthesis A c) k = (v k + 2 / 3) * c k := by
  calc
    _ = ∑ r, (∑ i, weight x i * (A k i * A r i)) * c r := by
      simp only [coeff, synthesis, Finset.mul_sum, Finset.sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [horth]

/-- Positivity follows by completing the square in the weighted norm. -/
theorem gramB_nonneg {A : κ → ι → ℝ} {v : κ → ℝ} {x : ι → ℝ}
    (horth : ∀ k r, ∑ i, weight x i * (A k i * A r i) =
      if k = r then v k + 2 / 3 else 0)
    (hlo : ∀ k, 0 < v k + 2 / 3) (hx : ∀ i, |x i| ≤ 1) (y : ι → ℝ) :
    0 ≤ quad (gramB A v x) y := by
  let c (k : κ) := (v k + 2 / 3)⁻¹ * coeff A x y k
  have hc (k : κ) : coeff A x (synthesis A c) k = coeff A x y k := by
    rw [coeff_synthesis horth]
    exact mul_inv_cancel_left₀ (hlo k).ne' _
  have he : (∑ i, weight x i * (y i - synthesis A c i) ^ 2) =
      (∑ i, weight x i * y i ^ 2) -
      2 * (∑ i, weight x i * y i * synthesis A c i) +
      (∑ i, weight x i * synthesis A c i * synthesis A c i) := by
    rw [Finset.mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [synthesis_inner, synthesis_inner] at he
  simp only [hc] at he
  have he' : (∑ k, coeff A x y k * c k) =
      ∑ k, (v k + 2 / 3)⁻¹ * coeff A x y k ^ 2 := by
    refine sum_congr rfl fun k _ => ?_
    unfold c
    ring
  rw [he'] at he
  rw [gramB_quad]
  have hn : 0 ≤ ∑ i, weight x i * (y i - synthesis A c i) ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (weight_nonneg hx i) (sq_nonneg _)
  linarith only [he, hn]

end Gram

/-! ## A fixed smooth cutoff shifted by log det U -/

/-- Log determinant of U in eigenvalue coordinates. -/
def logGram (v : κ → ℝ) := ∑ k, Real.log (v k + 2 / 3)

def cutoff (n : ℕ) (z : ℝ) : ℝ := Real.smoothTransition (z + n + 1)

def cutoffPrime (n : ℕ) (z : ℝ) : ℝ := deriv Real.smoothTransition (z + n + 1)

theorem cutoff_deriv (n : ℕ) (z : ℝ) : HasDerivAt (cutoff n) (cutoffPrime n z) z := by
  have h := (@Real.smoothTransition.contDiff 1).differentiable (by simp) (z + n + 1)
  unfold cutoff cutoffPrime
  simpa only [Function.comp_def, mul_one] using
    h.hasDerivAt.comp z (((hasDerivAt_id' z).add_const (n : ℝ)).add_const (1 : ℝ))

theorem cutoff_abs_le (n : ℕ) (z : ℝ) : |cutoff n z| ≤ 1 := by
  unfold cutoff
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private theorem transition_deriv_zero {t : ℝ} (ht : 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [lt_mem_nhds ht] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  exact he.deriv_eq.trans (hasDerivAt_const t (1 : ℝ)).deriv

private theorem continuous_transition_deriv : Continuous (deriv Real.smoothTransition) :=
  (@Real.smoothTransition.contDiff 1).continuous_deriv le_rfl

theorem cutoffPrime_bounded : ∃ C : ℝ, ∀ n z, |cutoffPrime n z| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_transition_deriv.continuousOn
  refine ⟨max C 0, fun n z => ?_⟩
  let t : ℝ := z + n + 1
  change |deriv Real.smoothTransition t| ≤ _
  by_cases hl : t < 0
  · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hl] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rw [he.deriv_eq, (hasDerivAt_const t (0 : ℝ)).deriv, abs_zero]
    exact le_max_right _ _
  by_cases hu : 1 < t
  · rw [transition_deriv_zero hu, abs_zero]
    exact le_max_right _ _
  rw [← Real.norm_eq_abs]
  exact (hC t ⟨le_of_not_gt hl, le_of_not_gt hu⟩).trans (le_max_left _ _)

theorem cutoff_tendsto (z : ℝ) : Tendsto (fun n => cutoff n z) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (-z)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (Real.smoothTransition.one_of_one_le
    (show 1 ≤ z + n + 1 by linarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr hn])).symm

theorem cutoffPrime_tendsto (z : ℝ) : Tendsto (fun n => cutoffPrime n z) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (-z)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (transition_deriv_zero
    (show 1 < z + n + 1 by linarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr hn])).symm

/-! ## (det-four) from the Gram data, (cut) and the inverse lemma -/

section Application

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Ω → κ → ι → ℝ} {v : Ω → κ → ℝ} {x : Ω → ι → ℝ}

/-- The second trace bound using only the diagonal entries of U. -/
theorem gram_second_moment {a δ : ℝ}
    (hrow : ∀ᵐ ω ∂μ, ∀ k, ∑ i, A ω k i ^ 2 = 1)
    (hdiag : ∀ᵐ ω ∂μ, ∀ k, ∑ i, weight (x ω) i * A ω k i ^ 2 = v ω k + 2 / 3)
    (hlo : ∀ᵐ ω ∂μ, ∀ k, 0 < v ω k + 2 / 3)
    (ht : AEStronglyMeasurable (fun ω => trPower (v ω) 2) μ)
    (hj : Integrable (fun ω => inverseEnergy (v ω)) μ)
    (hJ : (∫ ω, inverseEnergy (v ω) ∂μ) ≤ 2 * (a + 1 / 2) ^ 2 * δ) :
    (∫ ω, trPower (v ω) 2 ∂μ) ≤ 8 / 9 * (a + 1 / 2) ^ 2 * δ := by
  have hhi : ∀ᵐ ω ∂μ, ∀ k, v ω k + 2 / 3 ≤ 1 := by
    filter_upwards [hrow, hdiag] with ω hr he
    exact eigenvalue_le_one hr he
  have hit : Integrable (fun ω => trPower (v ω) 2) μ := by
    apply (hj.const_mul (4 / 9 : ℝ)).mono' ht
    filter_upwards [hlo, hhi] with ω hl hu
    have h2 : 0 ≤ trPower (v ω) 2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg h2]
    exact tr_two_le_inverse hl hu
  exact (second_moment hlo hhi hit hj).trans (by linarith only [hJ])

variable [DecidableEq ι] [DecidableEq κ]

def gramDivergence (A : κ → ι → ℝ) (v : κ → ℝ) (x : ι → ℝ) :=
  divergence (gramB A v x) x (gramL A v) A v

def gramFlux (A : κ → ι → ℝ) (v : κ → ℝ) (x : ι → ℝ) :=
  flux (gramB A v x) x (gramL A v) A v

/-- Fourth trace in terms of M and J. The weighted orthogonality hypothesis is
U = A W Aᵀ written in the chosen eigenbasis. The final hypothesis is (cut)
for the single vector field with components xᵢ aᵢᵀ V³ aᵢ. -/
theorem gram_fourth_raw {m : ℝ} (hm : 0 ≤ m)
    (hrow : ∀ᵐ ω ∂μ, ∀ k, ∑ i, A ω k i ^ 2 = 1)
    (hrho : ∀ᵐ ω ∂μ, ∀ i, rho (A ω) i ≤ m)
    (horth : ∀ᵐ ω ∂μ, ∀ k r, ∑ i, weight (x ω) i * (A ω k i * A ω r i) =
      if k = r then v ω k + 2 / 3 else 0)
    (hlo : ∀ᵐ ω ∂μ, ∀ k, 0 < v ω k + 2 / 3)
    (hx : ∀ᵐ ω ∂μ, ∀ i, |x ω i| ≤ 1)
    (hw : Integrable (fun ω => invWeight (x ω) (gramL (A ω) (v ω))) μ)
    (hj : Integrable (fun ω => inverseEnergy (v ω)) μ)
    (ht : AEStronglyMeasurable (fun ω => trPower (v ω) 4) μ)
    (hd : AEStronglyMeasurable (fun ω => gramDivergence (A ω) (v ω) (x ω)) μ)
    (hf : AEStronglyMeasurable (fun ω => gramFlux (A ω) (v ω) (x ω)) μ)
    (hz : AEStronglyMeasurable (fun ω => logGram (v ω)) μ)
    (hcut : ∀ n : ℕ,
      (∫ ω, cutoff n (logGram (v ω)) * gramDivergence (A ω) (v ω) (x ω) ∂μ) =
        2 * ∫ ω, cutoffPrime n (logGram (v ω)) * gramFlux (A ω) (v ω) (x ω) ∂μ) :
    (∫ ω, trPower (v ω) 4 ∂μ) ≤ m *
      (5 / 4 * (∫ ω, invWeight (x ω) (gramL (A ω) (v ω)) ∂μ) +
       4 / 3 * (∫ ω, inverseEnergy (v ω) ∂μ)) := by
  obtain ⟨C, hC⟩ := cutoffPrime_bounded
  refine fourth_moment_of_cutoff
    (B := fun ω => gramB (A ω) (v ω) (x ω))
    (l := fun ω => gramL (A ω) (v ω))
    (χ := fun n ω => cutoff n (logGram (v ω)))
    (χ' := fun n ω => cutoffPrime n (logGram (v ω))) (C := C)
    hm hrow hrho ?_ hlo hx ?_ ?_ ?_ ?_ hw hj ht hd hf ?_ ?_ ?_ ?_ ?_ ?_ hcut
  · filter_upwards [horth] with ω ho
    exact gram_diagonal ho
  · exact ae_of_all _ fun ω => gramB_symm (A ω) (v ω) (x ω)
  · filter_upwards [horth, hlo, hx] with ω ho hl h
    exact gramB_nonneg ho hl h
  · filter_upwards [hlo] with ω hl
    exact gramB_le hl (A ω) (x ω)
  · exact ae_of_all _ fun ω => gramB_diag (A ω) (v ω) (x ω)
  · intro n
    have hc : Continuous (cutoff n) :=
      Real.smoothTransition.continuous.comp ((continuous_id.add continuous_const).add continuous_const)
    exact hc.comp_aestronglyMeasurable hz
  · intro n
    have hc : Continuous (cutoffPrime n) :=
      continuous_transition_deriv.comp ((continuous_id.add continuous_const).add continuous_const)
    exact hc.comp_aestronglyMeasurable hz
  · exact fun n => ae_of_all _ fun ω => cutoff_abs_le n _
  · exact fun n => ae_of_all _ fun ω => hC n _
  · exact ae_of_all _ fun ω => cutoff_tendsto _
  · exact ae_of_all _ fun ω => cutoffPrime_tendsto _

/-- Substitution of the two inverse-lemma estimates in the Gram bound. -/
theorem gram_fourth_moment {a δ m : ℝ} (hm : 0 ≤ m) (hδ : 0 ≤ δ)
    (hrow : ∀ᵐ ω ∂μ, ∀ k, ∑ i, A ω k i ^ 2 = 1)
    (hrho : ∀ᵐ ω ∂μ, ∀ i, rho (A ω) i ≤ m)
    (horth : ∀ᵐ ω ∂μ, ∀ k r, ∑ i, weight (x ω) i * (A ω k i * A ω r i) =
      if k = r then v ω k + 2 / 3 else 0)
    (hlo : ∀ᵐ ω ∂μ, ∀ k, 0 < v ω k + 2 / 3)
    (hx : ∀ᵐ ω ∂μ, ∀ i, |x ω i| ≤ 1)
    (hw : Integrable (fun ω => invWeight (x ω) (gramL (A ω) (v ω))) μ)
    (hj : Integrable (fun ω => inverseEnergy (v ω)) μ)
    (hM : √(∫ ω, invWeight (x ω) (gramL (A ω) (v ω)) ∂μ) ≤ a * √δ)
    (hJ : (∫ ω, inverseEnergy (v ω) ∂μ) ≤ 2 * (a + 1 / 2) ^ 2 * δ)
    (ht : AEStronglyMeasurable (fun ω => trPower (v ω) 4) μ)
    (hd : AEStronglyMeasurable (fun ω => gramDivergence (A ω) (v ω) (x ω)) μ)
    (hf : AEStronglyMeasurable (fun ω => gramFlux (A ω) (v ω) (x ω)) μ)
    (hz : AEStronglyMeasurable (fun ω => logGram (v ω)) μ)
    (hcut : ∀ n : ℕ,
      (∫ ω, cutoff n (logGram (v ω)) * gramDivergence (A ω) (v ω) (x ω) ∂μ) =
        2 * ∫ ω, cutoffPrime n (logGram (v ω)) * gramFlux (A ω) (v ω) (x ω) ∂μ) :
    (∫ ω, trPower (v ω) 4 ∂μ) ≤ (5 / 4 * a ^ 2 + 8 / 3 * (a + 1 / 2) ^ 2) * m * δ := by
  exact fourth_of_inverse hm hδ hM hJ
    (gram_fourth_raw hm hrow hrho horth hlo hx hw hj ht hd hf hz hcut)

end Application

/-! ## Useful consequences for the inverse and compression estimates -/

omit [Fintype κ] in
/-- Strict positivity of the Gram eigenvalues in the open cube. -/
theorem eigenvalue_pos {A : κ → ι → ℝ} {v : κ → ℝ} {x : ι → ℝ}
    (hrow : ∀ k, ∑ i, A k i ^ 2 = 1)
    (hdiag : ∀ k, ∑ i, weight x i * A k i ^ 2 = v k + 2 / 3)
    (hx : ∀ i, |x i| < 1) (k : κ) : 0 < v k + 2 / 3 := by
  have hw (i : ι) : 0 < weight x i := by
    have h := abs_lt.mp (hx i)
    unfold weight
    nlinarith [mul_pos (sub_pos.mpr h.2) (show 0 < 1 + x i by linarith [h.1])]
  have hne : ∃ i, 0 < A k i ^ 2 := by
    by_contra! h
    have hn : ∑ i, A k i ^ 2 ≤ 0 := sum_nonpos fun i _ => h i
    rw [hrow] at hn
    norm_num at hn
  obtain ⟨i, hi⟩ := hne
  rw [← hdiag k]
  exact sum_pos' (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
    ⟨i, mem_univ _, mul_pos (hw i) hi⟩

section Consequences

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The squared errors in the coordinate tests are controlled by 10 M. -/
theorem err_second_moment {B : Ω → ι → ι → ℝ} {x l : Ω → ι → ℝ}
    (hx : ∀ᵐ ω ∂μ, ∀ i, |x ω i| ≤ 1)
    (hs : ∀ᵐ ω ∂μ, ∀ i j, B ω i j = B ω j i)
    (hpos : ∀ᵐ ω ∂μ, ∀ y, 0 ≤ quad (B ω) y)
    (hB : ∀ᵐ ω ∂μ, ∀ y, quad (B ω) y ≤ ∑ i, weight (x ω) i * y i ^ 2)
    (hw : Integrable (fun ω => invWeight (x ω) (l ω)) μ)
    (he : AEStronglyMeasurable (fun ω => ∑ i, err (B ω) (x ω) (l ω) i ^ 2) μ) :
    (∫ ω, ∑ i, err (B ω) (x ω) (l ω) i ^ 2 ∂μ) ≤
      10 * ∫ ω, invWeight (x ω) (l ω) ∂μ := by
  have h : ∀ᵐ ω ∂μ, (∑ i, err (B ω) (x ω) (l ω) i ^ 2) ≤ 10 * invWeight (x ω) (l ω) := by
    filter_upwards [hx, hs, hpos, hB] with ω h1 h2 h3 h4
    exact err_sq_sum_le h2 h3 h4 h1 _
  rw [← integral_const_mul]
  refine integral_mono_ae ((hw.const_mul (10 : ℝ)).mono' he ?_) (hw.const_mul _) h
  filter_upwards [h] with ω hb
  rwa [Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]

/-- Number of Gram eigenvalues below 1/3. -/
def lowCount (v : κ → ℝ) : ℝ := ((univ.filter fun k => v k + 2 / 3 < 1 / 3).card : ℝ)

theorem lowCount_le (v : κ → ℝ) : lowCount v ≤ 81 * trPower v 4 := by
  let s := univ.filter fun k => v k + 2 / 3 < 1 / 3
  have hs : s ⊆ (univ : Finset κ) := subset_univ _
  calc
    _ = ∑ _k ∈ s, (1 : ℝ) := by simp [lowCount, s]
    _ ≤ 81 * (∑ k ∈ s, v k ^ 4) := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun k hk => ?_
      have hv : v k + 2 / 3 < 1 / 3 := (mem_filter.mp hk).2
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by linarith : 1 / 3 ≤ -v k) 4
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity) (by norm_num)

theorem expected_lowCount_le {v : Ω → κ → ℝ}
    (ht : Integrable (fun ω => trPower (v ω) 4) μ)
    (hc : AEStronglyMeasurable (fun ω => lowCount (v ω)) μ) :
    (∫ ω, lowCount (v ω) ∂μ) ≤ 81 * ∫ ω, trPower (v ω) 4 ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono ((ht.const_mul (81 : ℝ)).mono' hc ?_) (ht.const_mul _)
    (fun ω => lowCount_le (v ω))
  refine ae_of_all _ fun ω => ?_
  have hp : 0 ≤ lowCount (v ω) := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hp]
  exact lowCount_le _

end Consequences

/-! ## Estimating M from J alone -/

omit [Fintype ι] in
theorem gramL_centered_sq (A : κ → ι → ℝ) (v : κ → ℝ) (i : ι) :
    (gramL A v i - 3 / 2 * rho A i) ^ 2 ≤ rho A i *
      ∑ k, ((v k + 2 / 3)⁻¹ - 3 / 2) ^ 2 * A k i ^ 2 := by
  have he : gramL A v i - 3 / 2 * rho A i =
      ∑ k, A k i * (((v k + 2 / 3)⁻¹ - 3 / 2) * A k i) := by
    rw [gramL, rho, Finset.mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  simpa only [rho, mul_pow] using (sum_mul_sq_le_sq_mul_sq univ (fun k => A k i)
    (fun k => ((v k + 2 / 3)⁻¹ - 3 / 2) * A k i))

theorem centered_invWeight_le {A : κ → ι → ℝ} {v : κ → ℝ} {x : ι → ℝ} {m : ℝ}
    (hrho : ∀ i, rho A i ≤ m)
    (hdiag : ∀ k, ∑ i, weight x i * A k i ^ 2 = v k + 2 / 3)
    (hx : ∀ i, |x i| ≤ 1) :
    ∑ i, weight x i * (gramL A v i - 3 / 2 * rho A i) ^ 2 ≤ m * inverseEnergy v := by
  calc
    _ ≤ ∑ i, weight x i * (m * ∑ k, ((v k + 2 / 3)⁻¹ - 3 / 2) ^ 2 * A k i ^ 2) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg hx i)
      exact (gramL_centered_sq A v i).trans
        (mul_le_mul_of_nonneg_right (hrho i) (sum_nonneg fun _ _ => by positivity))
    _ = _ := by
      simp only [Finset.mul_sum, inverseEnergy]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      calc
        _ = m * ((∑ i, weight x i * A k i ^ 2) * ((v k + 2 / 3)⁻¹ - 3 / 2) ^ 2) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          exact sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [hdiag]

/-- Pointwise comparison of the two inverse energies. -/
theorem invWeight_le {A : κ → ι → ℝ} {v : κ → ℝ} {x : ι → ℝ} {m δ : ℝ}
    (hrho : ∀ i, rho A i ≤ m) (hδ : ∑ i, rho A i ^ 2 ≤ δ)
    (hdiag : ∀ k, ∑ i, weight x i * A k i ^ 2 = v k + 2 / 3)
    (hx : ∀ i, |x i| ≤ 1) :
    invWeight x (gramL A v) ≤ 9 / 2 * δ + 2 * m * inverseEnergy v := by
  calc
    _ ≤ 9 / 2 * (∑ i, rho A i ^ 2) +
        2 * (∑ i, weight x i * (gramL A v i - 3 / 2 * rho A i) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have h1 := mul_nonneg (weight_nonneg hx i) (sq_nonneg (gramL A v i - 3 * rho A i))
      have h2 := mul_le_of_le_one_left (sq_nonneg (rho A i))
        (show weight x i ≤ 1 from sub_le_self _ (sq_nonneg _))
      linarith only [h1, h2]
    _ ≤ _ := by linarith only [hδ, centered_invWeight_le hrho hdiag hx]

section SingleInverse

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → κ → ι → ℝ} {v : Ω → κ → ℝ} {x : Ω → ι → ℝ}

theorem expected_invWeight_le {m δ : ℝ}
    (hrho : ∀ᵐ ω ∂μ, ∀ i, rho (A ω) i ≤ m)
    (hδ : ∀ᵐ ω ∂μ, ∑ i, rho (A ω) i ^ 2 ≤ δ)
    (hdiag : ∀ᵐ ω ∂μ, ∀ k, ∑ i, weight (x ω) i * A ω k i ^ 2 = v ω k + 2 / 3)
    (hx : ∀ᵐ ω ∂μ, ∀ i, |x ω i| ≤ 1)
    (hw : Integrable (fun ω => invWeight (x ω) (gramL (A ω) (v ω))) μ)
    (hj : Integrable (fun ω => inverseEnergy (v ω)) μ) :
    (∫ ω, invWeight (x ω) (gramL (A ω) (v ω)) ∂μ) ≤
      9 / 2 * δ + 2 * m * ∫ ω, inverseEnergy (v ω) ∂μ := by
  have hc := integrable_const (μ := μ) (9 / 2 * δ)
  have he := hj.const_mul (2 * m)
  have h := integral_mono_ae hw (hc.add he) (by
    filter_upwards [hrho, hδ, hdiag, hx] with ω h1 h2 h3 h4
    exact invWeight_le h1 h2 h3 h4)
  simp only [Pi.add_apply] at h
  rw [integral_add hc he, integral_const_mul (2 * m)] at h
  simpa using h

variable [DecidableEq ι] [DecidableEq κ]

/-- A fourth-moment reduction with **one** inverse-energy estimate. For the
uniform law on the section, the bound on the sum of squares of rho holds
with equality. The weighted energy M only needs to be measurable. -/
theorem gram_fourth_of_inverseEnergy {K m δ : ℝ} (hm : 0 ≤ m)
    (hrow : ∀ᵐ ω ∂μ, ∀ k, ∑ i, A ω k i ^ 2 = 1)
    (hrho : ∀ᵐ ω ∂μ, ∀ i, rho (A ω) i ≤ m)
    (hδ : ∀ᵐ ω ∂μ, ∑ i, rho (A ω) i ^ 2 ≤ δ)
    (horth : ∀ᵐ ω ∂μ, ∀ k r, ∑ i, weight (x ω) i * (A ω k i * A ω r i) =
      if k = r then v ω k + 2 / 3 else 0)
    (hx : ∀ᵐ ω ∂μ, ∀ i, |x ω i| < 1)
    (hj : Integrable (fun ω => inverseEnergy (v ω)) μ)
    (hJ : (∫ ω, inverseEnergy (v ω) ∂μ) ≤ K * δ)
    (hw : AEStronglyMeasurable (fun ω => invWeight (x ω) (gramL (A ω) (v ω))) μ)
    (ht : AEStronglyMeasurable (fun ω => trPower (v ω) 4) μ)
    (hd : AEStronglyMeasurable (fun ω => gramDivergence (A ω) (v ω) (x ω)) μ)
    (hf : AEStronglyMeasurable (fun ω => gramFlux (A ω) (v ω) (x ω)) μ)
    (hz : AEStronglyMeasurable (fun ω => logGram (v ω)) μ)
    (hcut : ∀ n : ℕ,
      (∫ ω, cutoff n (logGram (v ω)) * gramDivergence (A ω) (v ω) (x ω) ∂μ) =
        2 * ∫ ω, cutoffPrime n (logGram (v ω)) * gramFlux (A ω) (v ω) (x ω) ∂μ) :
    (∫ ω, trPower (v ω) 4 ∂μ) ≤ (45 / 8 + (5 / 2 * m + 4 / 3) * K) * m * δ := by
  have hdiag : ∀ᵐ ω ∂μ, ∀ k, ∑ i, weight (x ω) i * A ω k i ^ 2 = v ω k + 2 / 3 := by
    filter_upwards [horth] with ω ho
    exact gram_diagonal ho
  have hlo : ∀ᵐ ω ∂μ, ∀ k, 0 < v ω k + 2 / 3 := by
    filter_upwards [hrow, hdiag, hx] with ω hr he h
    exact eigenvalue_pos hr he h
  have hx' : ∀ᵐ ω ∂μ, ∀ i, |x ω i| ≤ 1 := by
    filter_upwards [hx] with ω h
    exact fun i => (h i).le
  have hiw : Integrable (fun ω => invWeight (x ω) (gramL (A ω) (v ω))) μ := by
    apply ((integrable_const (μ := μ) (9 / 2 * δ)).add (hj.const_mul (2 * m))).mono' hw
    filter_upwards [hrho, hδ, hdiag, hx'] with ω h1 h2 h3 h4
    have hn : 0 ≤ invWeight (x ω) (gramL (A ω) (v ω)) :=
      sum_nonneg fun i _ => mul_nonneg (weight_nonneg h4 i) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact invWeight_le h1 h2 h3 h4
  have hM := expected_invWeight_le hrho hδ hdiag hx' hiw hj
  have hF := gram_fourth_raw hm hrow hrho horth hlo hx' hiw hj ht hd hf hz hcut
  refine hF.trans ?_
  have h1 := mul_le_mul_of_nonneg_left hM hm
  have h2 := mul_le_mul_of_nonneg_left hJ hm
  linarith only [h1, h2, mul_le_mul_of_nonneg_left h2 hm]

end SingleInverse

end CubeSections.FourthMoment


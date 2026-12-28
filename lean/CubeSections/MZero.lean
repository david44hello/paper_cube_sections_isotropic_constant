-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
public import CubeSections.MomentTest
public import CubeSections.UniformReplace
public import CubeSections.Projection
@[expose] public section
noncomputable section
namespace CubeSections.MZero

open Matrix MeasureTheory Tangent Cutoff LinearIdentity MomentTest
open scoped Matrix Matrix.Norms.Frobenius ContDiff

variable {N k : ℕ} (S : Section N k)

/-- The fixed-projection term in the normal correction of §8. -/
def M₀ : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => ∫ z, weight (S.X z) i * S.P i j * weight (S.X z) j ∂S.law

/-! Use the constant 2/3 as center. The two terms it introduces disappear
under compression, and 1 - 3 xᵢ² is exactly three times the centered weight. -/

def c (x : Fin N → ℝ) (i : Fin N) : ℝ := weight x i - 2/3

def pair (i j : Fin N) : ℝ := ∫ z, c (S.X z) i * c (S.X z) j ∂S.law

def centered : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => S.P i j * pair S i j

def offset (i : Fin N) : ℝ := ∫ z, (2/3 : ℝ) * (weight (S.X z) i - 1/3) ∂S.law

theorem M₀_eq :
    M₀ S = centered S + diagonal (offset S) * S.P + S.P * diagonal (offset S) := by
  ext i j
  simp only [M₀, centered, pair, offset, Matrix.add_apply, Matrix.of_apply, diagonal_mul,
    mul_diagonal, ← integral_const_mul, ← integral_mul_const]
  have hx := S.X_cont
  rw [← integral_add, ← integral_add]
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by dsimp [c]; ring
  all_goals
    apply S.integral_continuous
    simp only [c, weight]
    fun_prop

theorem compress_eq (Y : Matrix (Fin N) (Fin N) ℝ) :
    S.Qᵀ * (M₀ S - Y) * S.Q = S.Qᵀ * (centered S - Y) * S.Q := by
  have hr : S.P * S.Q = 0 := by rw [Section.P, Matrix.mul_assoc, S.Q_ker, Matrix.mul_zero]
  have hl : S.Qᵀ * S.P = 0 := by
    simpa only [transpose_mul, S.projection_symm, transpose_zero] using congrArg transpose hr
  rw [M₀_eq, Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc S.Qᵀ S.P, hl,
    Matrix.zero_mul, add_zero, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
    Matrix.mul_assoc S.Qᵀ (diagonal _ * S.P), Matrix.mul_assoc (diagonal _), hr,
    Matrix.mul_zero, Matrix.mul_zero, add_zero, Matrix.mul_sub, Matrix.sub_mul]

theorem transpose_mul_le {a : ℕ} (X : Matrix (Fin N) (Fin a) ℝ) :
    ‖S.Qᵀ * X‖ ≤ ‖X‖ := by
  have hs : (S.Q * S.Qᵀ)ᵀ = S.Q * S.Qᵀ := by simp
  have hp : (S.Q * S.Qᵀ) * (S.Q * S.Qᵀ) = S.Q * S.Qᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S.Qᵀ, S.Q_orth, Matrix.one_mul]
  have he (Y : Matrix (Fin (N-k)) (Fin a) ℝ) : ‖S.Q * Y‖ ^ 2 = ‖Y‖ ^ 2 := by
    rw [Weighted.frobenius_sq, Weighted.frobenius_sq, transpose_mul,
      Matrix.mul_assoc, trace_mul_comm S.Q, Matrix.mul_assoc, Matrix.mul_assoc, S.Q_orth,
      Matrix.mul_one]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← he, ← Matrix.mul_assoc]
  exact pow_le_pow_left₀ (norm_nonneg _) (Projection.frobenius_projection_mul hs hp X) 2

theorem compress_le (X : Matrix (Fin N) (Fin N) ℝ) :
    ‖S.Qᵀ * X * S.Q‖ ≤ ‖X‖ := by
  rw [← Matrix.frobenius_norm_transpose (S.Qᵀ * X * S.Q), transpose_mul]
  exact (transpose_mul_le S _).trans ((Matrix.frobenius_norm_transpose _).le.trans
    (transpose_mul_le S X))

theorem c_sq_le {x : Fin N → ℝ} (hx : ∀ i, x i ^ 2 ≤ 1) (i : Fin N) :
    c x i ^ 2 ≤ 4/9 := by
  have hu := weight_le_one x i
  have hl := weight_nonneg hx i
  unfold c
  nlinarith only [hl, hu]

theorem mean_c_sq : mean (fun t => (1 - t ^ 2 - 2/3) ^ 2) = 4/45 := by
  have h (t : ℝ) : (1 - t ^ 2 - 2/3) ^ 2 = 1/9 + (-2/3) * t ^ 2 + t ^ 4 := by ring
  unfold mean
  simp_rw [h]
  repeat rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num [intervalIntegral.integral_const_mul, integral_pow]

theorem pair_diag (i : Fin N) : |pair S i i - 4/45| ≤ 8/9 * S.Dcoord i := by
  have hb (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
      |(1 - t ^ 2 - 2/3) ^ 2| ≤ 4/9 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact c_sq_le (x := fun _ : Fin N => t) (fun _ => by nlinarith [ht.1, ht.2]) i
  have h := S.marginal_error (f := fun t => (1 - t ^ 2 - 2/3) ^ 2) (by fun_prop) hb i
  rw [mean_c_sq, show (2 : ℝ) * (4/9) = 8/9 by norm_num] at h
  simpa only [pair, c, weight, ← sq] using h


theorem weight_mean (i : Fin N) :
    (∫ z, weight (S.X z) i ∂S.law) = 2/3 + S.Dcoord i / 3 := by
  have h := integral_W S i i
  rw [show S.Dcoord i / 3 = 1/3 * S.Dcoord i by ring]
  simpa only [W, diagonal_apply_eq, Matrix.one_apply_eq, mul_one] using h

/-- The variance differs from the moment about 2/3 by the squared shift of the mean. -/
theorem variance_eq (i : Fin N) :
    (∫ z, (weight (S.X z) i - (∫ y, weight (S.X y) i ∂S.law)) ^ 2 ∂S.law) =
      pair S i i - (S.Dcoord i / 3) ^ 2 := by
  have hx := S.X_cont
  have hi : Integrable (fun z => c (S.X z) i) S.law :=
    S.integral_continuous (by unfold c weight; fun_prop)
  have hii : Integrable (fun z => c (S.X z) i * c (S.X z) i) S.law :=
    S.integral_continuous (by unfold c weight; fun_prop)
  have hav : (∫ z, c (S.X z) i ∂S.law) = S.Dcoord i / 3 := by
    unfold c
    rw [integral_sub (S.integral_continuous
      (show Continuous (fun z => weight (S.X z) i) by unfold weight; fun_prop))
      (integrable_const _), weight_mean]
    simp
  have he (x : Fin N → ℝ) :
      (weight x i - (2/3 + S.Dcoord i / 3)) ^ 2 =
      c x i * c x i - (2 * (S.Dcoord i / 3)) * c x i + (S.Dcoord i / 3) ^ 2 := by
    unfold c
    ring
  simp_rw [weight_mean, he]
  rw [integral_add (hii.sub' (hi.const_mul _)) (integrable_const _),
    integral_sub hii (hi.const_mul _), integral_const_mul, hav, integral_const, pair]
  simp only [probReal_univ, one_smul]
  ring

theorem variance_error (i : Fin N) :
    |(∫ z, (weight (S.X z) i - (∫ y, weight (S.X y) i ∂S.law)) ^ 2 ∂S.law) - 4/45| ≤
      S.Dcoord i := by
  have hu : S.Dcoord i ≤ 1 := sub_le_self _ (mul_nonneg (by norm_num)
    (integral_nonneg fun _ => sq_nonneg _))
  have hs := mul_le_of_le_one_right (S.Dcoord_nonneg i) hu
  rw [variance_eq, abs_le]
  obtain ⟨hl, hr⟩ := abs_le.mp (pair_diag S i)
  constructor <;> nlinarith only [hl, hr, hs, S.Dcoord_nonneg i, sq_nonneg (S.Dcoord i)]

/-! The off-diagonal identity and two scalar second moments. -/

theorem deriv_c (x : Fin N → ℝ) (a j : Fin N) :
    HasDerivAt (fun t => c (coordLine x a t) j) ((Pi.single j (-2 * x j) : Fin N → ℝ) a) 0 := by
  apply ((((hasDerivAt_coordLine x a j).pow 2).const_sub 1).sub_const (2/3)).congr_deriv
  by_cases h : a = j
  · subst a
    simp
  · simp [h]

theorem pair_offdiag (hm : S.m < 1/2) {i j : Fin N} (hij : i ≠ j) :
    3 * pair S i j =
      (∫ z, err S.A (S.X z) i * c (S.X z) j ∂S.law) -
      2 * ∫ z, WPW S.A (S.X z) i j * (S.X z i * S.X z j) ∂S.law := by
  have ht := det_test S hm i (g := fun x => c x j)
    (dg := fun x => Pi.single j (-2 * x j)) (by unfold c weight; fun_prop)
    (fun x a => deriv_c x a j)
  have hd (x : Fin N → ℝ) :
      x i * (B S.A (weight x) *ᵥ Pi.single j (-2 * x j)) i =
        2 * (WPW S.A x i j * (x i * x j)) := by
    have hb : B S.A (weight x) i j = -WPW S.A x i j := by
      rw [B, Matrix.sub_apply, W, diagonal_apply_ne _ hij, zero_sub]
      rfl
    rw [mulVec, dotProduct_single, hb]
    ring
  simp_rw [hd, integral_const_mul] at ht
  rw [← ht, pair, ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by dsimp [c, weight]; ring

theorem WPW_row_sq_le {A : Matrix (Fin k) (Fin N) ℝ} {x : Fin N → ℝ}
    (hu : IsUnit (U A (weight x))) (hx : ∀ i, |x i| < 1) (i : Fin N) :
    ∑ j, WPW A x i j ^ 2 ≤ WPW A x i i := by
  let w := weight x
  have he : ∑ j, P A w i j * w j * P A w j i = P A w i i := by
    have h : (P A w * W w * P A w) i i = P A w i i :=
      congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M i i) (PWP hu)
    rw [Matrix.mul_apply] at h
    simpa only [W, Matrix.mul_diagonal] using h
  rw [WPW_diag]
  change _ ≤ w i ^ 2 * P A w i i
  rw [← he, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hs : P A w j i = P A w i j := congrArg (fun M => M i j) (P_symm A w)
  have hw : w j ^ 2 ≤ w j := by
    rw [sq]
    exact mul_le_of_le_one_right (weight_nonneg (cube_sq hx) j) (weight_le_one x j)
  rw [hs]
  simp only [WPW, W, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change (w i * P A w i j * w j) ^ 2 ≤ _
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans_eq (by ring)

def err₂ (i : Fin N) : ℝ := ∫ z, err S.A (S.X z) i ^ 2 ∂S.law
def wpw₂ (i j : Fin N) : ℝ := ∫ z, WPW S.A (S.X z) i j ^ 2 ∂S.law
def wpwDiag (i : Fin N) : ℝ := ∫ z, WPW S.A (S.X z) i i ∂S.law

theorem err₂_nonneg (i : Fin N) : 0 ≤ err₂ S i := integral_nonneg fun _ => sq_nonneg _
theorem wpw₂_nonneg (i j : Fin N) : 0 ≤ wpw₂ S i j := integral_nonneg fun _ => sq_nonneg _

theorem integrable_wpw₂ (i j : Fin N) :
    Integrable (fun z => WPW S.A (S.X z) i j ^ 2) S.law := by
  apply (integrable_WPW S i i).mono' ((integrable_WPW S i j).aestronglyMeasurable.pow 2)
  filter_upwards [S.ae_open, ae_unit S] with z hx hu
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (Finset.single_le_sum (f := fun a => WPW S.A (S.X z) i a ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans (WPW_row_sq_le hu hx i)

theorem sum_wpw₂_le (i : Fin N) : ∑ j, wpw₂ S i j ≤ wpwDiag S i := by
  unfold wpw₂ wpwDiag
  rw [← integral_finsetSum _ (fun j _ => integrable_wpw₂ S i j)]
  apply integral_mono_ae (integrable_finsetSum _ (fun j _ => integrable_wpw₂ S i j))
    (integrable_WPW S i i)
  filter_upwards [S.ae_open, ae_unit S] with z hx hu
  exact WPW_row_sq_le hu hx i

theorem sum_err₂_le {m₀ : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    ∑ i, err₂ S i ≤ 10 * (2 / (1 - Real.sqrt (2*m₀)))^2 * S.δ := by
  unfold err₂
  rw [← integral_finsetSum _ (fun i _ => integrable_err_sq S (hm.trans_lt h₀) i)]
  exact err_second_uniform S hm h₀


theorem integral_test_sq_le {f : E (N-k) → ℝ} {g : (Fin N → ℝ) → ℝ}
    (hf : Integrable f S.law) (hf₂ : Integrable (fun z => f z ^ 2) S.law)
    (hg : Continuous g) (hg₁ : ∀ x, (∀ i, |x i| < 1) → g x ^ 2 ≤ 1) :
    (∫ z, f z * g (S.X z) ∂S.law) ^ 2 ≤ ∫ z, f z ^ 2 ∂S.law := by
  have hi : Integrable (fun z => g (S.X z) ^ 2) S.law :=
    S.integral_continuous ((hg.comp S.X_cont).pow 2)
  have hle : (∫ z, g (S.X z) ^ 2 ∂S.law) ≤ 1 := by
    simpa using integral_mono_ae hi (integrable_const (1 : ℝ))
      (S.ae_open.mono fun z hx => hg₁ _ hx)
  exact (integral_product_sq_le (g := fun z => g (S.X z)) hf₂ hi
    (hf.mul_of_top_left (top_X S hg))).trans
    (mul_le_of_le_one_right (integral_nonneg fun z => sq_nonneg (f z)) hle)

private theorem combine_sq {a b t u v : ℝ} (ht : 3 * t = a - 2 * b)
    (ha : a ^ 2 ≤ u) (hb : b ^ 2 ≤ v) : t ^ 2 ≤ u + v := by
  have h := congrArg (fun x : ℝ => x ^ 2) ht
  nlinarith only [h, ha, hb, sq_nonneg (2 * a + b), sq_nonneg a, sq_nonneg b]

theorem pair_offdiag_sq_le (hm : S.m < 1/2) {i j : Fin N} (hij : i ≠ j) :
    pair S i j ^ 2 ≤ err₂ S i + wpw₂ S i j := by
  apply combine_sq (pair_offdiag S hm hij)
  · apply integral_test_sq_le S (g := fun x => c x j) (integrable_err S hm i)
      (integrable_err_sq S hm i) (by unfold c weight; fun_prop)
    intro x hx
    exact (c_sq_le (cube_sq hx) j).trans (by norm_num)
  · apply integral_test_sq_le S (g := fun x => x i * x j) (integrable_WPW S i j)
      (integrable_wpw₂ S i j) (by fun_prop)
    intro x hx
    rw [mul_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _) (cube_sq hx j)).trans (cube_sq hx i)

/-! Sum the diagonal and off-diagonal bounds one row at a time. -/

def residual : Matrix (Fin N) (Fin N) ℝ := centered S - (4/45 : ℝ) • diagonal S.ρ

theorem entry_sq_le (hm : S.m < 1/2) (i j : Fin N) :
    residual S i j ^ 2 ≤
      (if i = j then S.ρ i ^ 2 * S.Dcoord i ^ 2 else 0) +
      S.P i j ^ 2 * err₂ S i + S.m * S.ρ i * wpw₂ S i j := by
  have h1 := mul_nonneg (sq_nonneg (S.P i j)) (err₂_nonneg S i)
  have h2 := mul_nonneg (mul_nonneg S.m_pos.le (S.ρ_nonneg i)) (wpw₂_nonneg S i j)
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    refine le_trans ?_ ((le_add_of_nonneg_right h1).trans (le_add_of_nonneg_right h2))
    have he : residual S i i = S.ρ i * (pair S i i - 4/45) := by
      simp only [residual, centered, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul, diagonal_apply_eq, Section.ρ]
      ring
    rw [he, mul_pow]
    exact mul_le_mul_of_nonneg_left (by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((pair_diag S i).trans
        (mul_le_of_le_one_left (S.Dcoord_nonneg i) (by norm_num))) 2) (sq_nonneg _)
  · simp only [residual, centered, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, diagonal_apply_ne _ hij, mul_zero, sub_zero, ite_eq_right hij, zero_add, mul_pow]
    have hp : S.P i j ^ 2 ≤ S.m * S.ρ i := by
      rw [mul_comm S.m]
      exact (Projection.P₀_entry_sq S i j).trans
        (mul_le_mul_of_nonneg_left (S.ρ_le_m j) (S.ρ_nonneg i))
    refine (mul_le_mul_of_nonneg_left (pair_offdiag_sq_le S hm hij) (sq_nonneg _)).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hp (wpw₂_nonneg S i j))

theorem row_sq_le (hm : S.m < 1/2) (i : Fin N) :
    ∑ j, residual S i j ^ 2 ≤
      S.ρ i ^ 2 * S.Dcoord i ^ 2 + S.ρ i * err₂ S i + S.m * S.ρ i * wpwDiag S i := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun j _ => entry_sq_le S hm i j).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    Projection.P₀_row_sq, ← Finset.mul_sum]
  simpa using add_le_add (le_refl (S.ρ i ^ 2 * S.Dcoord i ^ 2 + S.ρ i * err₂ S i))
    (mul_le_mul_of_nonneg_left (sum_wpw₂_le S i) (mul_nonneg S.m_pos.le (S.ρ_nonneg i)))

theorem row_sq_le' (hm : S.m < 1/2) (i : Fin N) :
    ∑ j, residual S i j ^ 2 ≤
      S.m * (S.Dcoord i ^ 2 + err₂ S i + (S.ρ i ^ 2 + wpwDiag S i ^ 2)) := by
  have hρ : S.ρ i ^ 2 ≤ S.m := by
    rw [sq]
    exact (mul_le_of_le_one_right (S.ρ_nonneg i)
      ((S.ρ_le_m i).trans (by linarith only [hm]))).trans (S.ρ_le_m i)
  have hy : S.ρ i * wpwDiag S i ≤ S.ρ i ^ 2 + wpwDiag S i ^ 2 := by
    nlinarith only [sq_nonneg (S.ρ i - wpwDiag S i), sq_nonneg (S.ρ i), sq_nonneg (wpwDiag S i)]
  refine (row_sq_le S hm i).trans ?_
  rw [mul_add S.m, mul_add S.m, mul_assoc S.m (S.ρ i)]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hρ (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (S.ρ_le_m i) (err₂_nonneg S i)))
    (mul_le_mul_of_nonneg_left hy S.m_pos.le)


theorem residual_sq_le (hm : S.m < 1/2) :
    ‖residual S‖ ^ 2 ≤ S.m *
      ((∑ i, S.Dcoord i ^ 2) + (∑ i, err₂ S i) + (S.δ + S.M)) := by
  rw [Weighted.frobenius_sq_sum, Finset.sum_comm]
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => row_sq_le' S hm i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add le_rfl ?_)) S.m_pos.le
  simpa only [wpwDiag, WPW_diag] using sum_integral_w₂l_sq_le S hm

/-- Uniform squared Frobenius constant for the fixed-projection term. -/
def constant (m₀ : ℝ) : ℝ :=
  1 + (11 + (1 + 2 / Real.sqrt 3)^2) * (2 / (1 - Real.sqrt (2*m₀)))^2

theorem constant_pos (m₀ : ℝ) : 0 < constant m₀ := by
  unfold constant
  positivity

theorem residual_sq_le_uniform {m₀ : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    ‖residual S‖ ^ 2 ≤ constant m₀ * S.m * S.δ := by
  have h := hm.trans_lt h₀
  have hD := sum_Dcoord_sq_le S h
  have hM := S.M_le_uniform hm h₀ hD
  have hD' := hD.trans (mul_le_mul_of_nonneg_left hM (sq_nonneg _))
  refine (residual_sq_le S h).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hD' (sum_err₂_le S hm h₀)) (add_le_add (le_refl S.δ) hM))
    S.m_pos.le).trans_eq (by unfold constant; ring)

/-- §8, fixed-projection part of (det-M), in the orthonormal coordinates of the section. -/
theorem compression {m₀ : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    ‖S.Qᵀ * (M₀ S - (4/45 : ℝ) • diagonal S.ρ) * S.Q‖ ^ 2 ≤
      constant m₀ * S.m * S.δ := by
  rw [compress_eq]
  exact (pow_le_pow_left₀ (norm_nonneg _) (compress_le S (residual S)) 2).trans
    (residual_sq_le_uniform S hm h₀)

/-- The same estimate after inserting the factor 3/2 in (det-M). -/
theorem compression_scaled {m₀ : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    ‖S.Qᵀ * ((3/2 : ℝ) • M₀ S - (2/15 : ℝ) • diagonal S.ρ) * S.Q‖ ^ 2 ≤
      (9/4 * constant m₀) * S.m * S.δ := by
  rw [show (2/15 : ℝ) = 3/2 * (4/45) by norm_num, ← smul_smul, ← smul_sub,
    Matrix.mul_smul, Matrix.smul_mul, norm_smul, mul_pow]
  exact (mul_le_mul_of_nonneg_left (compression S hm h₀) (sq_nonneg _)).trans_eq (by
    rw [Real.norm_eq_abs, sq_abs]
    ring)

/-- To finish (det-M) for the averaged normal correction Z = E[WPW],
it suffices to control its compressed difference from (3/2) M₀. -/
theorem normal_correction_le {m₀ : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2)
    (Z : Matrix (Fin N) (Fin N) ℝ) :
    ‖S.Qᵀ * (Z - (2/15 : ℝ) • diagonal S.ρ) * S.Q‖ ^ 2 ≤
      2 * ‖S.Qᵀ * (Z - (3/2 : ℝ) • M₀ S) * S.Q‖ ^ 2 +
      (9/2 * constant m₀) * S.m * S.δ := by
  let X := S.Qᵀ * (Z - (3/2 : ℝ) • M₀ S) * S.Q
  let Y := S.Qᵀ * ((3/2 : ℝ) • M₀ S - (2/15 : ℝ) • diagonal S.ρ) * S.Q
  have he : S.Qᵀ * (Z - (2/15 : ℝ) • diagonal S.ρ) * S.Q = X + Y := by
    unfold X Y
    rw [← Matrix.add_mul, ← Matrix.mul_add, sub_add_sub_cancel]
  have hy : ‖Y‖ ^ 2 ≤ (9/4 * constant m₀) * S.m * S.δ := compression_scaled S hm h₀
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le X Y) 2).trans ?_
  change (‖X‖ + ‖Y‖) ^ 2 ≤ 2 * ‖X‖ ^ 2 + _
  nlinarith only [sq_nonneg (‖X‖ - ‖Y‖), hy]

end CubeSections.MZero


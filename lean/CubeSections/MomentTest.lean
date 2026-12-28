-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
public import CubeSections.LinearIdentity
public import CubeSections.InverseWeight
public import CubeSections.FourthMoment
@[expose] public section
noncomputable section
namespace CubeSections.MomentTest

open Matrix MeasureTheory Tangent Cutoff LinearIdentity
open scoped Matrix ContDiff

variable {N k : ℕ} {A : Matrix (Fin k) (Fin N) ℝ} {x : Fin N → ℝ}

/-! §8. The coordinate test and its two Gram trace consequences. -/

/-- The coordinate error e′ with the drift r = BLx. -/
def err (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  weight x i ^ 2 * l A (weight x) i - 2 * r A x i * x i

variable {g : (Fin N → ℝ) → ℝ} {dg : (Fin N → ℝ) → Fin N → ℝ}

def singleField (g : (Fin N → ℝ) → ℝ) (i : Fin N) (x : Fin N → ℝ) : Fin N → ℝ :=
  Pi.single i (x i * g x)

theorem smooth_singleField (hg : ContDiff ℝ ∞ g) (i : Fin N) :
    ContDiff ℝ ∞ (singleField g i) := by
  apply contDiff_pi.mpr
  intro a
  by_cases ha : a = i
  · subst a
    simp only [singleField, Pi.single_eq_same]
    exact (contDiff_apply ℝ (fun _ : Fin N => ℝ) i).mul hg
  · simp only [singleField, Pi.single_eq_of_ne ha]
    exact contDiff_const

theorem cross_singleField (A : Matrix (Fin k) (Fin N) ℝ) (g : (Fin N → ℝ) → ℝ)
    (i : Fin N) (x : Fin N → ℝ) :
    cross A (singleField g i) x = r A x i * x i * g x := by
  rw [cross, field, singleField, dotProduct_mulVec, ← mulVec_transpose, B_symm,
    dotProduct_single, ← mul_assoc]
  rfl

theorem div_singleField (hu : IsUnit (U A (weight x))) (hk : A *ᵥ x = 0)
    (i : Fin N) (hdg : ∀ j, HasDerivAt (fun t => g (coordLine x j t)) (dg x j) 0) :
    coordDiv (field A (singleField g i)) x =
      (1 - 3 * x i ^ 2) * g x - err A x i * g x +
        x i * (B A (weight x) *ᵥ dg x) i := by
  let dv : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun a b =>
    if b = i then ((if a = i then g x else 0) + x i * dg x a) else 0
  have hd (a b : Fin N) : HasDerivAt (fun t => singleField g i (coordLine x a t) b)
      (dv a b) 0 := by
    by_cases hb : b = i
    · subst b
      simpa [singleField, dv, Matrix.one_apply, ite_mul] using
        (hasDerivAt_coordLine x a i).fun_mul (hdg a)
    · simp only [singleField, Pi.single_eq_of_ne hb, dv, of_apply, ite_eq_right hb]
      exact hasDerivAt_const _ _
  have ht : ∑ a, ∑ b, B A (weight x) a b * dv a b =
      B A (weight x) i i * g x + x i * (B A (weight x) *ᵥ dg x) i := by
    simp only [dv, of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      mul_add, Finset.sum_add_distrib, mulVec, dotProduct, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have hs : B A (weight x) a i = B A (weight x) i a :=
      congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M i a) (B_symm A (weight x))
    rw [hs]
    ring
  have hb : B A (weight x) i i = weight x i - weight x i ^ 2 * l A (weight x) i := by
    rw [B, Matrix.sub_apply, ← WPW_diag]
    simp [W, WPW]
  have hc : (L A (weight x) *ᵥ x) ⬝ᵥ (B A (weight x) *ᵥ singleField g i x) =
      r A x i * x i * g x := cross_singleField _ _ _ _
  rw [coordDiv_field (dv := dv) hu hd, fieldDiv_eq hk, hc, ht, hb, singleField,
    dotProduct_single, err, weight]
  ring

theorem continuous_dg (hg : ContDiff ℝ ∞ g)
    (hdg : ∀ x j, HasDerivAt (fun t => g (coordLine x j t)) (dg x j) 0) (j : Fin N) :
    Continuous (fun x => dg x j) := by
  have he (x : Fin N → ℝ) : dg x j = fderiv ℝ g x (Pi.single j 1) := by
    have hi : HasDerivAt (coordLine x j) (Pi.single j (1 : ℝ)) 0 := by
      simpa only [coordLine, one_smul] using!
        ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add x
    exact (hdg x j).unique ((hg.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hi (coordLine_zero x j).symm)
  simp_rw [he]
  exact (hg.continuous_fderiv (by simp)).clm_apply continuous_const

variable (S : Section N k)

theorem top_X (hg : Continuous g) : MemLp (fun z => g (S.X z)) ⊤ S.law := by
  obtain ⟨C, hC⟩ := S.compact.exists_bound_of_continuousOn (hg.comp S.X_cont).continuousOn
  apply memLp_top_of_bound (hg.measurable.comp S.measurable_X).aestronglyMeasurable C
  filter_upwards [S.ae_open] with z hz
  exact hC z (fun i => (hz i).le)

theorem integrable_err (hm : S.m < 1/2) (i : Fin N) :
    Integrable (fun z => err S.A (S.X z) i) S.law := by
  simp only [err, mul_assoc (2 : ℝ)]
  exact (integrable_w₂l S i).sub' ((integrable_rX S hm i i).const_mul _)

theorem integrable_err_mul (hm : S.m < 1/2) (i : Fin N) (hg : Continuous g) :
    Integrable (fun z => err S.A (S.X z) i * g (S.X z)) S.law :=
  (integrable_err S hm i).mul_of_top_left (top_X S hg)

theorem integrable_derivative (i : Fin N) (hdg : ∀ j, Continuous (fun x => dg x j)) :
    Integrable (fun z => S.X z i * (B S.A (weight (S.X z)) *ᵥ dg (S.X z)) i) S.law := by
  simp only [mulVec, dotProduct, Finset.mul_sum]
  apply integrable_finsetSum
  intro j _
  exact ((integrable_B S i j).mul_of_top_left (top_X S (hdg j))).mul_of_top_right
    (top_X S (continuous_apply i))

/-- Equation (det-test) for any smooth scalar test with specified coordinate derivatives. -/
theorem det_test (hm : S.m < 1/2) (i : Fin N) (hg : ContDiff ℝ ∞ g)
    (hdg : ∀ x j, HasDerivAt (fun t => g (coordLine x j t)) (dg x j) 0) :
    (∫ z, (1 - 3 * S.X z i ^ 2) * g (S.X z) ∂S.law) =
      (∫ z, err S.A (S.X z) i * g (S.X z) ∂S.law) -
      ∫ z, S.X z i * (B S.A (weight (S.X z)) *ᵥ dg (S.X z)) i ∂S.law := by
  have h₁ : Integrable (fun z => (1 - 3 * S.X z i ^ 2) * g (S.X z)) S.law := by
    have hx := S.X_cont
    have hg₀ := hg.continuous
    exact S.integral_continuous (by fun_prop)
  have h₂ := integrable_err_mul S hm i hg.continuous
  have h₃ := integrable_derivative S i (continuous_dg hg hdg)
  have hd : (fun z => coordDiv (field S.A (singleField g i)) (S.X z)) =ᵐ[S.law]
      (fun z => (1 - 3 * S.X z i ^ 2) * g (S.X z) - err S.A (S.X z) i * g (S.X z) +
        S.X z i * (B S.A (weight (S.X z)) *ᵥ dg (S.X z)) i) := by
    filter_upwards [ae_unit S] with z hu
    exact div_singleField hu (S.X_ker z) i (hdg _)
  have hv := fun y (_ : IsUnit (U S.A (weight y))) => (smooth_singleField hg i).contDiffAt (x := y)
  have hc : Integrable (fun z => cross S.A (singleField g i) (S.X z)) S.law := by
    simp_rw [cross_singleField]
    exact (integrable_rX S hm i i).mul_of_top_left (top_X S hg.continuous)
  have hz := integral_div_zero S.rows S.measurable_X S.ae_open hv (S.flux_zero hv)
    (((h₁.sub h₂).add h₃).congr hd.symm) hc
  rw [integral_congr_ae hd, integral_add (h₁.sub' h₂) h₃, integral_sub h₁ h₂] at hz
  linarith only [hz]

/-- Summing (det-test) for a family of scalar tests, as in (det-M). -/
theorem det_test_sum (hm : S.m < 1/2)
    {g : Fin N → (Fin N → ℝ) → ℝ} {dg : Fin N → (Fin N → ℝ) → Fin N → ℝ}
    (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hdg : ∀ i x j, HasDerivAt (fun t => g i (coordLine x j t)) (dg i x j) 0) :
    (∫ z, ∑ i, (1 - 3 * S.X z i ^ 2) * g i (S.X z) ∂S.law) =
      (∫ z, ∑ i, err S.A (S.X z) i * g i (S.X z) ∂S.law) -
      ∫ z, ∑ i, S.X z i * (B S.A (weight (S.X z)) *ᵥ dg i (S.X z)) i ∂S.law := by
  have h₁ (i : Fin N) : Integrable (fun z => (1 - 3 * S.X z i ^ 2) * g i (S.X z)) S.law := by
    have hx := S.X_cont
    have hg₀ := (hg i).continuous
    exact S.integral_continuous (by fun_prop)
  rw [integral_finsetSum _ (fun i _ => h₁ i),
    integral_finsetSum _ (fun i _ => integrable_err_mul S hm i (hg i).continuous),
    integral_finsetSum _ (fun i _ => integrable_derivative S i (continuous_dg (hg i) (hdg i))),
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => det_test S hm i (hg i) (hdg i)

/-- For m < 1/2 and smooth g, use the Fréchet derivative in the test identity. -/
theorem det_test_fderiv (hm : S.m < 1/2) (i : Fin N) (hg : ContDiff ℝ ∞ g) :
    (∫ z, (1 - 3 * S.X z i ^ 2) * g (S.X z) ∂S.law) =
      (∫ z, err S.A (S.X z) i * g (S.X z) ∂S.law) -
      ∫ z, S.X z i * (B S.A (weight (S.X z)) *ᵥ
        (fun j => fderiv ℝ g (S.X z) (Pi.single j 1))) i ∂S.law := by
  apply det_test S hm i hg (dg := fun x j => fderiv ℝ g x (Pi.single j 1))
  intro x j
  have hi : HasDerivAt (coordLine x j) (Pi.single j (1 : ℝ)) 0 := by
    simpa only [coordLine, one_smul] using!
      ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add x
  exact (hg.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hi
    (coordLine_zero x j).symm

theorem sum_err_sq_le (hA : A * Aᵀ = 1) (hx : ∀ i, |x i| < 1) :
    ∑ i, err A x i ^ 2 ≤ 10 * Mstar A (weight x) := by
  calc
    _ ≤ 2 * (∑ i, (weight x i ^ 2 * l A (weight x) i) ^ 2) +
        8 * ∑ i, r A x i ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      unfold err
      nlinarith only [sq_nonneg (weight x i ^ 2 * l A (weight x) i + 2 * r A x i * x i),
        mul_le_of_le_one_right (sq_nonneg (r A x i)) (cube_sq hx i)]
    _ ≤ _ := by linarith only [sum_w₂l_sq_le A hx, sum_r_sq_le hA hx]

theorem integrable_sum_err_sq (hm : S.m < 1/2) :
    Integrable (fun z => ∑ i, err S.A (S.X z) i ^ 2) S.law := by
  apply ((S.M_integrable hm).const_mul (10 : ℝ)).mono'
  · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      (integrable_err S hm i).aestronglyMeasurable.pow 2
  filter_upwards [S.ae_open] with z hx
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact sum_err_sq_le S.rows hx

theorem integrable_err_sq (hm : S.m < 1/2) (i : Fin N) :
    Integrable (fun z => err S.A (S.X z) i ^ 2) S.law := by
  apply (integrable_sum_err_sq S hm).mono' ((integrable_err S hm i).aestronglyMeasurable.pow 2)
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact Finset.single_le_sum (f := fun a => err S.A (S.X z) a ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem err_second (hm : S.m < 1/2) :
    (∫ z, ∑ i, err S.A (S.X z) i ^ 2 ∂S.law) ≤ 10 * S.M := by
  rw [Section.M, ← integral_const_mul]
  apply integral_mono_ae (integrable_sum_err_sq S hm) ((S.M_integrable hm).const_mul _)
  exact S.ae_open.mono fun _ hx => sum_err_sq_le S.rows hx

theorem sum_integral_err_sq_le (hm : S.m < 1/2) :
    (∑ i, ∫ z, err S.A (S.X z) i ^ 2 ∂S.law) ≤ 10 * S.M := by
  rw [← integral_finsetSum _ (fun i _ => integrable_err_sq S hm i)]
  exact err_second S hm

theorem err_second_uniform {m₀ : ℝ} (hm : S.m ≤ m₀) (hm₀ : m₀ < 1/2) :
    (∫ z, ∑ i, err S.A (S.X z) i ^ 2 ∂S.law) ≤ 10 * (2 / (1 - Real.sqrt (2*m₀)))^2 * S.δ := by
  rw [mul_assoc]
  exact (err_second S (hm.trans_lt hm₀)).trans (mul_le_mul_of_nonneg_left
    (S.M_le_uniform hm hm₀ (sum_Dcoord_sq_le S (hm.trans_lt hm₀))) (by norm_num))

/-! Rotate the rows at a single point. No measurability of the eigenbasis is used. -/

/-- Centered Gram matrix U - (2/3) I. -/
def V (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :=
  U A (weight x) - (2/3 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)

theorem herm (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :
    (U A (weight x)).IsHermitian := by
  simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial, U, W, transpose_mul,
    transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

def rot (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (herm A x).eigenvectorUnitary

def rows (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) := (rot A x)ᵀ * A

def eig (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :=
  (herm A x).eigenvalues

def centered (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (p : Fin k) :=
  eig A x p - 2/3

theorem shift (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (p : Fin k) :
    centered A x p + 2/3 = eig A x p := sub_add_cancel _ _

theorem rot_left (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :
    (rot A x)ᵀ * rot A x = 1 := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact Unitary.coe_star_mul_self (herm A x).eigenvectorUnitary

theorem rot_right (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :
    rot A x * (rot A x)ᵀ = 1 := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact Unitary.coe_mul_star_self (herm A x).eigenvectorUnitary

theorem spectral (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :
    U A (weight x) = rot A x * diagonal (eig A x) * (rot A x)ᵀ := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (herm A x).spectral_theorem

theorem rows_normalized (hA : A * Aᵀ = 1) (x : Fin N → ℝ) (p : Fin k) :
    ∑ i, rows A x p i ^ 2 = 1 := by
  have h : rows A x * (rows A x)ᵀ = 1 := by
    rw [rows, transpose_mul, transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc A, hA, Matrix.one_mul, rot_left]
  simpa only [Matrix.mul_apply, transpose_apply, one_apply_eq, sq] using
    congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M p p) h

theorem rho_rows (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (i : Fin N) :
    FourthMoment.rho (rows A x) i = rho A i := by
  change ∑ a, rows A x a i ^ 2 = rho A i
  rw [← rho_eq, rho, rows, transpose_mul, transpose_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (rot A x), rot_right, Matrix.one_mul]
  rfl

theorem rows_orthogonal (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (p q : Fin k) :
    ∑ i, FourthMoment.weight x i * (rows A x p i * rows A x q i) =
      if p = q then centered A x p + 2/3 else 0 := by
  have h : U (rows A x) (weight x) = diagonal (eig A x) := by
    calc
      _ = (rot A x)ᵀ * U A (weight x) * rot A x := by
        simp only [U, rows, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = _ := by
        rw [spectral A x, ← Matrix.mul_assoc, ← Matrix.mul_assoc, rot_left, Matrix.one_mul,
          Matrix.mul_assoc, rot_left, Matrix.mul_one]
  rw [shift, ← diagonal_apply, ← h, U, W, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_diagonal, transpose_apply]
  change weight x i * _ = _
  ring

theorem eig_pos (hA : A * Aᵀ = 1) (hx : ∀ i, |x i| < 1) (p : Fin k) :
    0 < eig A x p := (open_cube_posDef hA hx).eigenvalues_pos p

theorem spectral_mul (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ)
    (u w : Fin k → ℝ) :
    rot A x * diagonal u * (rot A x)ᵀ * (rot A x * diagonal w * (rot A x)ᵀ) =
      rot A x * diagonal (fun i => u i * w i) * (rot A x)ᵀ := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (rot A x)ᵀ (rot A x),
    rot_left, Matrix.mul_one, Matrix.mul_assoc _ (diagonal u), diagonal_mul_diagonal]

theorem spectral_sub (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ)
    (u : Fin k → ℝ) (c : ℝ) :
    rot A x * diagonal u * (rot A x)ᵀ - c • (1 : Matrix (Fin k) (Fin k) ℝ) =
      rot A x * diagonal (fun i => u i - c) * (rot A x)ᵀ := by
  have h : diagonal (fun i => u i - c) =
      diagonal u - c • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [h, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, rot_right]

theorem spectral_trace (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ)
    (u : Fin k → ℝ) :
    (rot A x * diagonal u * (rot A x)ᵀ).trace = ∑ i, u i := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, rot_left, Matrix.one_mul, trace_diagonal]

theorem spectral_V_pow (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (p : ℕ) :
    V A x ^ p = rot A x * diagonal (fun i => centered A x i ^ p) * (rot A x)ᵀ := by
  induction p with
  | zero => simp only [pow_zero, diagonal_one, Matrix.mul_one, rot_right]
  | succ p ih =>
    rw [pow_succ, ih, V, spectral A x, spectral_sub, spectral_mul]
    simp only [centered, pow_succ]

theorem trPower_eq (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (p : ℕ) :
    FourthMoment.trPower (centered A x) p = (V A x ^ p).trace := by
  rw [spectral_V_pow, spectral_trace]
  rfl

theorem spectral_T (hA : A * Aᵀ = 1) (hx : ∀ i, |x i| < 1) :
    T A (weight x) = rot A x * diagonal (fun i => (eig A x i)⁻¹) * (rot A x)ᵀ := by
  apply Matrix.inv_eq_right_inv
  rw [spectral A x, spectral_mul]
  have h (i : Fin k) : eig A x i * (eig A x i)⁻¹ = 1 := mul_inv_cancel₀ (eig_pos hA hx i).ne'
  simp only [h, diagonal_one, Matrix.mul_one, rot_right]

theorem inverseEnergy_eq (hA : A * Aᵀ = 1) (hx : ∀ i, |x i| < 1) :
    FourthMoment.inverseEnergy (centered A x) = InverseWeight.traceError A (weight x) := by
  rw [InverseWeight.traceError, spectral_T hA hx, spectral_sub, sq, spectral_mul,
    spectral A x, spectral_mul, spectral_trace]
  simp only [FourthMoment.inverseEnergy, shift, sq]

theorem logGram_eq (hA : A * Aᵀ = 1) (hx : ∀ i, |x i| < 1) :
    FourthMoment.logGram (centered A x) = logDet A x := by
  have he : (U A (weight x)).det = ∏ i, eig A x i := (herm A x).det_eq_prod_eigenvalues
  rw [logDet, he, Real.log_prod fun i _ => (eig_pos hA hx i).ne']
  simp only [FourthMoment.logGram, shift]

theorem sandwich_eq (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (u : Fin k → ℝ)
    (i j : Fin N) :
    (Aᵀ * (rot A x * diagonal u * (rot A x)ᵀ) * A) i j =
      ∑ p, u p * (rows A x p i * rows A x p j) := by
  have he : Aᵀ * (rot A x * diagonal u * (rot A x)ᵀ) * A =
      (rows A x)ᵀ * diagonal u * rows A x := by
    simp only [rows, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [he, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_diagonal, transpose_apply]
  ring

theorem kernel_eq (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (p : ℕ) (i j : Fin N) :
    FourthMoment.kernel (rows A x) (centered A x) p i j = (Aᵀ * V A x ^ p * A) i j := by
  rw [spectral_V_pow, sandwich_eq]
  rfl

theorem P_eq (hA : A * Aᵀ = 1) (hx : ∀ i, |x i| < 1) (i j : Fin N) :
    P A (weight x) i j = ∑ p, (centered A x p + 2/3)⁻¹ *
      (rows A x p i * rows A x p j) := by
  rw [P, spectral_T hA hx, sandwich_eq]
  simp only [shift]

theorem gramL_eq (hA : A * Aᵀ = 1) (hx : ∀ i, |x i| < 1) :
    FourthMoment.gramL (rows A x) (centered A x) = l A (weight x) :=
  funext fun i => (P_eq hA hx i i).symm

theorem gramB_eq (hA : A * Aᵀ = 1) (hx : ∀ i, |x i| < 1) :
    FourthMoment.gramB (rows A x) (centered A x) x = fun i j => B A (weight x) i j := by
  funext i j
  change (if i = j then weight x i else 0) - weight x i * weight x j *
    (∑ p, (centered A x p + 2/3)⁻¹ * (rows A x p i * rows A x p j)) = B A (weight x) i j
  rw [← P_eq hA hx, B, Matrix.sub_apply, W, mul_diagonal, diagonal_mul,
    diagonal_apply]
  ring

open scoped Matrix.Norms.Operator

theorem smooth_V (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :
    ContDiffAt ℝ ∞ (V A) x := (smooth_U A x).sub contDiffAt_const

theorem continuous_trace_pow (A : Matrix (Fin k) (Fin N) ℝ) (p : ℕ) :
    Continuous (fun x => (V A x ^ p).trace) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (ContDiffAt.sum fun i _ => smooth_entry ((smooth_V A x).pow p) i i).continuousAt

theorem integrable_trace_pow (p : ℕ) :
    Integrable (fun z => (V S.A (S.X z) ^ p).trace) S.law :=
  S.integral_continuous ((continuous_trace_pow S.A p).comp S.X_cont)

theorem integrable_trPower (p : ℕ) :
    Integrable (fun z => FourthMoment.trPower (centered S.A (S.X z)) p) S.law := by
  simp_rw [trPower_eq]
  exact integrable_trace_pow S p

theorem inv_ae :
    (fun z => FourthMoment.inverseEnergy (centered S.A (S.X z))) =ᵐ[S.law]
      (fun z => InverseWeight.traceError S.A (weight (S.X z))) :=
  S.ae_open.mono fun _ hx => inverseEnergy_eq S.rows hx

theorem integrable_inverse (hm : S.m < 1/2) :
    Integrable (fun z => FourthMoment.inverseEnergy (centered S.A (S.X z))) S.law :=
  (S.J_integrable hm).congr (inv_ae S).symm

theorem inverse_uniform {m₀ : ℝ} (hm : S.m ≤ m₀) (hm₀ : m₀ < 1/2) :
    (∫ z, FourthMoment.inverseEnergy (centered S.A (S.X z)) ∂S.law) ≤
      2 * (2 / (1 - Real.sqrt (2*m₀)) + 1/2)^2 * S.δ := by
  rw [integral_congr_ae (inv_ae S)]
  exact S.J_le_uniform hm hm₀ (sum_Dcoord_sq_le S (hm.trans_lt hm₀))

/-- First inequality of (det-four). -/
theorem gram_second {m₀ : ℝ} (hm : S.m ≤ m₀) (hm₀ : m₀ < 1/2) :
    (∫ z, (V S.A (S.X z) ^ 2).trace ∂S.law) ≤
      8/9 * (2 / (1 - Real.sqrt (2*m₀)) + 1/2)^2 * S.δ := by
  simp_rw [← trPower_eq]
  refine FourthMoment.gram_second_moment (x := S.X) (A := fun z => rows S.A (S.X z))
    (Filter.Eventually.of_forall fun _ => rows_normalized S.rows _)
    (Filter.Eventually.of_forall fun _ => FourthMoment.gram_diagonal (rows_orthogonal _ _))
    ?_ (integrable_trPower S 2).aestronglyMeasurable (integrable_inverse S (hm.trans_lt hm₀))
      (inverse_uniform S hm hm₀)
  filter_upwards [S.ae_open] with z hz
  intro p
  rw [shift]
  exact eig_pos S.rows hz p

/-! Differentiate the cubic in the original coordinates, with the basis fixed at x. -/

def cubic (A : Matrix (Fin k) (Fin N) ℝ) (i : Fin N) (x : Fin N → ℝ) :=
  (Aᵀ * V A x ^ (3 : ℕ) * A : Matrix (Fin N) (Fin N) ℝ) i i

def cubicField (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (i : Fin N) :=
  x i * cubic A i x

theorem smooth_cubic (A : Matrix (Fin k) (Fin N) ℝ) (i : Fin N) :
    ContDiff ℝ ∞ (cubic A i) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    smooth_entry (smooth_sandwich ((smooth_V A x).pow 3) Aᵀ A) i i

theorem smooth_cubicField (A : Matrix (Fin k) (Fin N) ℝ) :
    ContDiff ℝ ∞ (cubicField A) :=
  contDiff_pi.mpr fun i => (contDiff_apply ℝ (fun _ : Fin N => ℝ) i).mul (smooth_cubic A i)

theorem cubic_eq (A : Matrix (Fin k) (Fin N) ℝ) (i : Fin N) (x : Fin N → ℝ) :
    cubic A i x = FourthMoment.test (rows A x) (centered A x) i :=
  (kernel_eq _ _ _ _ _).symm

theorem insertion (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ)
    (i j : Fin N) (p q : ℕ) :
    (Aᵀ * (V A x ^ p * dU A x j * V A x ^ q) * A) i i =
      -2 * x j * FourthMoment.kernel (rows A x) (centered A x) p i j *
        FourthMoment.kernel (rows A x) (centered A x) q i j := by
  have h : Aᵀ * (V A x ^ p * dU A x j * V A x ^ q) * A =
      (Aᵀ * V A x ^ p * A) * dW x j * (Aᵀ * V A x ^ q * A) := by
    simp only [dU, Matrix.mul_assoc]
  rw [h, dW_sandwich, ← kernel_eq, ← kernel_eq]
  simp only [FourthMoment.kernel, mul_comm (rows A x _ j) (rows A x _ i)]

theorem hasDerivAt_cubic (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (i j : Fin N) :
    HasDerivAt (fun t => cubic A i (coordLine x j t))
      (FourthMoment.slope (rows A x) (centered A x) x i j) 0 := by
  have hv : HasDerivAt (fun t => V A (coordLine x j t)) (dU A x j) 0 :=
    (hasDerivAt_U A x j).sub_const _
  have h₃ : HasDerivAt (fun t => V A (coordLine x j t) ^ 3)
      (V A x ^ 0 * dU A x j * V A x ^ 2 + V A x ^ 1 * dU A x j * V A x ^ 1 +
       V A x ^ 2 * dU A x j * V A x ^ 0) 0 := by
    simpa only [Pi.mul_apply, pow_zero, pow_one, pow_succ, Matrix.one_mul, Matrix.mul_one,
      coordLine_zero, Matrix.add_mul, Matrix.mul_assoc] using! (hv.fun_mul hv).fun_mul hv
  apply (hasDerivAt_entry (hasDerivAt_sandwich h₃ Aᵀ A) i i).congr_deriv
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    Matrix.add_apply, Matrix.add_apply, insertion, insertion, insertion]
  unfold FourthMoment.slope
  ring

theorem hasDerivAt_cubicField (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (i j : Fin N) :
    HasDerivAt (fun t => cubicField A (coordLine x j t) i)
      (FourthMoment.fieldPartial (rows A x) (centered A x) x i j) 0 := by
  apply ((hasDerivAt_coordLine x j i).fun_mul (hasDerivAt_cubic A x i j)).congr_deriv
  simp only [FourthMoment.fieldPartial, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    coordLine_zero, cubic_eq]

theorem gramFlux_eq (hA : A * Aᵀ = 1) (hx : ∀ i, |x i| < 1) :
    FourthMoment.gramFlux (rows A x) (centered A x) x = cross A (cubicField A) x := by
  unfold FourthMoment.gramFlux
  rw [gramB_eq hA hx, gramL_eq hA hx]
  rw [cross, first, field, L, funext (mulVec_diagonal (l A (weight x)) x)]
  simp only [FourthMoment.flux, FourthMoment.action,
    cubicField, cubic_eq, mulVec, dotProduct]

theorem gramDivergence_eq (hA : A * Aᵀ = 1) (hx : ∀ i, |x i| < 1) (hk : A *ᵥ x = 0) :
    FourthMoment.gramDivergence (rows A x) (centered A x) x =
      coordDiv (field A (cubicField A)) x := by
  let dv : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun j i => FourthMoment.fieldPartial (rows A x) (centered A x) x i j
  have hd (j i : Fin N) : HasDerivAt (fun t => cubicField A (coordLine x j t) i)
      (dv j i) 0 := hasDerivAt_cubicField _ _ _ _
  unfold FourthMoment.gramDivergence
  rw [gramB_eq hA hx, gramL_eq hA hx, coordDiv_field (dv := dv) (open_cube_posDef hA hx).isUnit hd,
    fieldDiv_eq hk, dotProduct_mulVec, ← mulVec_transpose, B_symm]
  rw [Finset.sum_comm (f := fun j i => B A (weight x) j i * dv j i)]
  rw [L, funext (mulVec_diagonal (l A (weight x)) x), dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [FourthMoment.divergence, FourthMoment.action, mulVec,
    dotProduct, dv, of_apply, cubicField, cubic_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem continuousAt_divergence (hu : IsUnit (U A (weight x))) :
    ContinuousAt (coordDiv (field A (cubicField A))) x := by
  let tr : ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) →ₗ[ℝ] ℝ :=
    (LinearMap.trace ℝ _).comp (ContinuousLinearMap.coeLM ℝ)
  have hs (y) (hy : IsUnit (U A (weight y))) : ContDiffAt ℝ ∞ (field A (cubicField A)) y :=
    smooth_field hy (smooth_cubicField A).contDiffAt
  have hc : ContinuousAt (tr ∘ fderiv ℝ (field A (cubicField A))) x :=
    tr.continuous_of_finiteDimensional.continuousAt.comp
      ((hs x hu).continuousAt_fderiv (by simp))
  apply hc.congr_of_eventuallyEq
  filter_upwards [eventually_unit_U hu] with y hy
  exact coordDiv_trace ((hs y hy).differentiableAt (by simp)).hasFDerivAt

theorem measurable_divergence :
    AEStronglyMeasurable (fun z => FourthMoment.gramDivergence (rows S.A (S.X z))
      (centered S.A (S.X z)) (S.X z)) S.law := by
  apply (ae_meas S.measurable_X (ae_unit S) (f := coordDiv (field S.A (cubicField S.A)))
    (fun _ hu => continuousAt_divergence hu)).congr
  filter_upwards [S.ae_open] with z hx
  exact (gramDivergence_eq S.rows hx (S.X_ker z)).symm

theorem measurable_flux :
    AEStronglyMeasurable (fun z => FourthMoment.gramFlux (rows S.A (S.X z))
      (centered S.A (S.X z)) (S.X z)) S.law := by
  apply (ae_meas S.measurable_X (ae_unit S) (f := cross S.A (cubicField S.A))
    (fun _ hu => continuousAt_cross hu (smooth_cubicField S.A).contDiffAt)).congr
  filter_upwards [S.ae_open] with z hx
  exact (gramFlux_eq S.rows hx).symm

theorem measurable_logGram :
    AEStronglyMeasurable (fun z => FourthMoment.logGram (centered S.A (S.X z))) S.law := by
  apply (ae_meas S.measurable_X (ae_unit S) (f := logDet S.A)
    (fun y hu => (smooth_det_U S.A y).continuousAt.log (det_U_ne hu))).congr
  filter_upwards [S.ae_open] with z hx
  exact (logGram_eq S.rows hx).symm

theorem integrable_invWeight (hm : S.m < 1/2) :
    Integrable (fun z => FourthMoment.invWeight (S.X z)
      (FourthMoment.gramL (rows S.A (S.X z)) (centered S.A (S.X z)))) S.law := by
  apply (S.M_integrable hm).congr
  filter_upwards [S.ae_open] with z hx
  rw [gramL_eq S.rows hx]
  rfl

/-- The actual integral of the cut-off field, expressed in the eigenbasis at each point. -/
theorem gram_cutoff (n : ℕ) :
    (∫ z, FourthMoment.cutoff n (FourthMoment.logGram (centered S.A (S.X z))) *
       FourthMoment.gramDivergence (rows S.A (S.X z)) (centered S.A (S.X z)) (S.X z) ∂S.law) =
      2 * ∫ z, FourthMoment.cutoffPrime n (FourthMoment.logGram (centered S.A (S.X z))) *
        FourthMoment.gramFlux (rows S.A (S.X z)) (centered S.A (S.X z)) (S.X z) ∂S.law := by
  have hv := fun y (_ : IsUnit (U S.A (weight y))) =>
    (smooth_cubicField S.A).contDiffAt (x := y)
  refine Eq.trans ?_ ((integral_cut S.rows S.measurable_X S.ae_open hv (S.flux_zero hv) n).trans ?_)
  · apply integral_congr_ae
    filter_upwards [S.ae_open] with z hx
    rw [logGram_eq S.rows hx, gramDivergence_eq S.rows hx (S.X_ker z)]
    rfl
  · congr 1
    apply integral_congr_ae
    filter_upwards [S.ae_open] with z hx
    rw [logGram_eq S.rows hx, gramFlux_eq S.rows hx, ← (FourthMoment.cutoff_deriv n _).deriv]
    rfl

/-- The coefficient of m δ from (det-four) depends only on the cap m₀. -/
def fourthConstant (m₀ : ℝ) : ℝ :=
  45/8 + (5/2 * m₀ + 4/3) * (2 * (2 / (1 - Real.sqrt (2*m₀)) + 1/2)^2)

/-- Second inequality of (det-four). -/
theorem gram_fourth {m₀ : ℝ} (hm : S.m ≤ m₀) (hm₀ : m₀ < 1/2) :
    (∫ z, (V S.A (S.X z) ^ 4).trace ∂S.law) ≤ fourthConstant m₀ * S.m * S.δ := by
  have ht := hm.trans_lt hm₀
  simp_rw [← trPower_eq]
  refine (FourthMoment.gram_fourth_of_inverseEnergy
    (x := S.X) (A := fun z => rows S.A (S.X z)) (v := fun z => centered S.A (S.X z))
    S.m_pos.le (Filter.Eventually.of_forall fun _ => rows_normalized S.rows _)
    ?_ ?_ (Filter.Eventually.of_forall fun _ => rows_orthogonal _ _) S.ae_open
    (integrable_inverse S ht) (inverse_uniform S hm hm₀)
    (integrable_invWeight S ht).aestronglyMeasurable (integrable_trPower S 4).aestronglyMeasurable
    (measurable_divergence S) (measurable_flux S) (measurable_logGram S)
    (gram_cutoff S)).trans ?_
  · refine Filter.Eventually.of_forall fun z i => ?_
    rw [rho_rows]
    exact S.ρ_le_m i
  · refine Filter.Eventually.of_forall fun z => ?_
    simp only [rho_rows]
    exact le_rfl
  · apply mul_le_mul_of_nonneg_right _ S.δ_pos.le
    apply mul_le_mul_of_nonneg_right _ S.m_pos.le
    unfold fourthConstant
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num)) le_rfl) (by positivity))

end CubeSections.MomentTest

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
public import CubeSections.TangentIntegral
public import CubeSections.Deficit
@[expose] public section
noncomputable section
namespace CubeSections.LinearIdentity

open Matrix MeasureTheory Tangent Cutoff
open scoped Matrix ContDiff

/-! §5, equation (linear). The field is B times `test i j`. Its cutoff correction
is controlled by the same product rᵢ xⱼ as in the divergence. The bound
`sum_r_sq_le` therefore supplies both integrability for cutoff removal and
the second moment needed for `sum_Dcoord_sq_le`. -/

variable {N k : ℕ} {A : Matrix (Fin k) (Fin N) ℝ} {x : Fin N → ℝ}

/-- The vector multiplied by B in the test for (linear). -/
def test (i j : Fin N) (x : Fin N → ℝ) : Fin N → ℝ := Pi.single i (x j)

abbrev r (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) : Fin N → ℝ :=
  B A (weight x) *ᵥ (L A (weight x) *ᵥ x)

theorem smooth_test (i j : Fin N) (x : Fin N → ℝ) :
    ContDiffAt ℝ ∞ (test i j) x := by
  apply contDiffAt_pi.mpr
  intro a
  by_cases h : a = i
  · subst a
    simpa [test] using (contDiffAt_pi.mp (contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := x)) j)
  · simp only [test, Pi.single_eq_of_ne h]
    exact contDiffAt_const

theorem B_symm (A : Matrix (Fin k) (Fin N) ℝ) (w : Fin N → ℝ) :
    (B A w)ᵀ = B A w := by
  simp only [B, transpose_sub, transpose_mul, P_symm, W, diagonal_transpose, Matrix.mul_assoc]

theorem cross_test (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (i j : Fin N) :
    cross A (test i j) x = r A x i * x j := by
  rw [cross, field, test, dotProduct_mulVec, ← mulVec_transpose, B_symm, dotProduct_single]
  rfl

theorem div_test (h : IsUnit (U A (weight x))) (hk : A *ᵥ x = 0) (i j : Fin N) :
    coordDiv (field A (test i j)) x =
      B A (weight x) i j - 2 * (x i * x j) + 2 * (r A x i * x j) := by
  let dv : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun a b => if b = i then (1 : Matrix (Fin N) (Fin N) ℝ) a j else 0
  have hd (a b : Fin N) : HasDerivAt (fun t => test i j (coordLine x a t) b) (dv a b) 0 := by
    by_cases hb : b = i
    · subst b
      simpa [test, dv] using hasDerivAt_coordLine x a j
    · simp only [dv, of_apply, ite_eq_right hb, test, Pi.single_eq_of_ne hb]
      exact hasDerivAt_const _ _
  have ht : ∑ a, ∑ b, B A (weight x) a b * dv a b = B A (weight x) i j := by
    calc
      _ = B A (weight x) j i := by simp [dv, Matrix.one_apply, mul_ite]
      _ = _ := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M i j) (B_symm A (weight x))
  have hc : (L A (weight x) *ᵥ x) ⬝ᵥ (B A (weight x) *ᵥ test i j x) = r A x i * x j :=
    cross_test _ _ _ _
  rw [coordDiv_field (v := test i j) (dv := dv) h hd, fieldDiv_eq hk, hc, ht,
    test, dotProduct_single]
  ring

/-- Upper quadratic bound for B in the open cube. -/
theorem B_quad_le (A : Matrix (Fin k) (Fin N) ℝ) (hx : ∀ i, |x i| < 1)
    (v : Fin N → ℝ) : v ⬝ᵥ (B A (weight x) *ᵥ v) ≤ v ⬝ᵥ v := by
  apply (quad_le (W_sub_B_psd A (weight_nonneg (cube_sq hx))) v).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [W, mulVec_diagonal]
  nlinarith only [mul_nonneg (sub_nonneg.mpr (weight_le_one x i)) (sq_nonneg (v i))]

theorem B_abs_le (hA : A * Aᵀ = 1) (hx : ∀ i, |x i| < 1) (i j : Fin N) :
    |B A (weight x) i j| ≤ 1 := by
  have hp := B_psd (open_cube_posDef hA hx).isUnit (weight_nonneg (cube_sq hx))
  have hb (a : Fin N) : Pi.single a (1 : ℝ) ⬝ᵥ (B A (weight x) *ᵥ Pi.single a 1) ≤ 1 := by
    apply (B_quad_le A hx _).trans
    simp
  simpa [mulVec] using mixed_abs_le hp (hb i) (hb j)

/-- Control all coordinates at once by testing Cauchy–Schwarz for B against BLx. -/
theorem sum_r_sq_le (hA : A * Aᵀ = 1) (hx : ∀ i, |x i| < 1) :
    ∑ i, r A x i ^ 2 ≤ Mstar A (weight x) := by
  have hw := weight_nonneg (cube_sq hx)
  have hp := B_psd (open_cube_posDef hA hx).isUnit hw
  have h₁ := B_quad_le A hx (r A x)
  have h₂ := (B_form_le A hw x).trans (zSq_le A hw (cube_sq hx))
  have hn : 0 ≤ r A x ⬝ᵥ r A x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hc : (r A x ⬝ᵥ r A x) ^ 2 ≤ (r A x ⬝ᵥ r A x) * Mstar A (weight x) :=
    (mixed_sq_le hp (r A x) (L A (weight x) *ᵥ x)).trans
      (mul_le_mul h₁ h₂ (quad_nonneg hp _) hn)
  have he : (∑ i, r A x i ^ 2) = r A x ⬝ᵥ r A x := by simp [dotProduct, sq]
  rw [he]
  rcases hn.eq_or_lt with h | h
  · rw [← h]
    exact Mstar_nonneg A hw
  · rw [sq] at hc
    exact le_of_mul_le_mul_left hc h

variable (S : Section N k)

theorem ae_unit : ∀ᵐ z ∂S.law, IsUnit (U S.A (weight (S.X z))) :=
  S.ae_open.mono fun _ hx => (open_cube_posDef S.rows hx).isUnit

theorem integrable_B (i j : Fin N) :
    Integrable (fun z => B S.A (weight (S.X z)) i j) S.law := by
  apply (integrable_const (1 : ℝ)).mono' (ae_meas S.measurable_X (ae_unit S)
    (f := fun x => B S.A (weight x) i j) fun _ hu => (smooth_entry (smooth_B hu) i j).continuousAt)
  filter_upwards [S.ae_open] with z hx
  rw [Real.norm_eq_abs]
  exact B_abs_le S.rows hx i j

theorem integrable_XX (i j : Fin N) :
    Integrable (fun z => S.X z i * S.X z j) S.law := by
  have hm (a : Fin N) := (measurable_pi_apply a).comp S.measurable_X
  apply (integrable_const (1 : ℝ)).mono' (((hm i).mul (hm j)).aestronglyMeasurable)
  filter_upwards [S.ae_open] with z hx
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hx j).le).trans (hx i).le

theorem integrable_r_sq (hm : S.m < 1/2) (i : Fin N) :
    Integrable (fun z => r S.A (S.X z) i ^ 2) S.law := by
  apply (S.M_integrable hm).mono' (ae_meas S.measurable_X (ae_unit S)
    (f := fun x => r S.A x i ^ 2) fun x hu =>
      ((contDiffAt_pi.mp (smooth_field hu (smooth_first x hu)) i).continuousAt.pow 2))
  filter_upwards [S.ae_open] with z hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (Finset.single_le_sum (f := fun a => r S.A (S.X z) a ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (sum_r_sq_le S.rows hx)

theorem integrable_rX (hm : S.m < 1/2) (i j : Fin N) :
    Integrable (fun z => r S.A (S.X z) i * S.X z j) S.law := by
  have hc (x : Fin N → ℝ) (hu : IsUnit (U S.A (weight x))) :
      ContinuousAt (fun y => r S.A y i * y j) x := by
    simp_rw [← cross_test]
    exact continuousAt_cross hu (smooth_test _ _ _)
  apply ((integrable_r_sq S hm i).add (integrable_const (1 : ℝ))).mono'
    (ae_meas S.measurable_X (ae_unit S) hc)
  filter_upwards [S.ae_open] with z hx
  rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  apply (mul_le_of_le_one_right (abs_nonneg _) (hx j).le).trans
  nlinarith only [sq_abs (r S.A (S.X z) i), sq_nonneg (|r S.A (S.X z) i| - 1)]

/-- Equation (linear), with both indices free, under the normalized section law. -/
theorem linear (hm : S.m < 1/2) (i j : Fin N) :
    2 * (∫ z, S.X z i * S.X z j ∂S.law) =
      (∫ z, B S.A (weight (S.X z)) i j ∂S.law) +
      2 * (∫ z, r S.A (S.X z) i * S.X z j ∂S.law) := by
  have hb := integrable_B S i j
  have hx := (integrable_XX S i j).const_mul (2 : ℝ)
  have hr := integrable_rX S hm i j
  have hd : (fun z => coordDiv (field S.A (test i j)) (S.X z)) =ᵐ[S.law]
      (fun z => B S.A (weight (S.X z)) i j - 2 * (S.X z i * S.X z j) +
        2 * (r S.A (S.X z) i * S.X z j)) := by
    filter_upwards [ae_unit S] with z hu
    exact div_test hu (S.X_ker z) i j
  have hv := fun x (_ : IsUnit (U S.A (weight x))) => smooth_test i j x
  have hc : Integrable (fun z => cross S.A (test i j) (S.X z)) S.law := by
    simp_rw [cross_test]
    exact hr
  have hz := integral_div_zero S.rows S.measurable_X S.ae_open hv (S.flux_zero hv)
    (((hb.sub hx).add (hr.const_mul 2)).congr hd.symm) hc
  rw [integral_congr_ae hd, integral_add (hb.sub' hx) (hr.const_mul 2),
    integral_sub hb hx, integral_const_mul, integral_const_mul] at hz
  linarith only [hz]

abbrev WPW (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :=
  W (weight x) * P A (weight x) * W (weight x)

theorem WPW_diag (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (i : Fin N) :
    WPW A x i i = weight x i ^ 2 * l A (weight x) i := by
  simp only [WPW, W, mul_diagonal, diagonal_mul, l, diag_apply]
  ring

theorem integrable_W (i j : Fin N) :
    Integrable (fun z => W (weight (S.X z)) i j) S.law := by
  by_cases h : i = j
  · subst j
    simpa [W, weight, sq] using (integrable_const (1 : ℝ)).sub' (integrable_XX S i i)
  · simp [W, h]

theorem integrable_WPW (i j : Fin N) :
    Integrable (fun z => WPW S.A (S.X z) i j) S.law := by
  simpa only [B, Matrix.sub_apply, sub_sub_cancel, WPW] using
    (integrable_W S i j).sub' (integrable_B S i j)

theorem integrable_w₂l (i : Fin N) :
    Integrable (fun z => weight (S.X z) i ^ 2 * l S.A (weight (S.X z)) i) S.law := by
  simpa only [WPW_diag] using integrable_WPW S i i

theorem integral_W (i j : Fin N) :
    (∫ z, W (weight (S.X z)) i j ∂S.law) =
      (2/3 : ℝ) * (1 : Matrix (Fin N) (Fin N) ℝ) i j + 1/3 * diagonal S.Dcoord i j := by
  by_cases h : i = j
  · subst j
    simp only [W, diagonal_apply_eq, Matrix.one_apply_eq, weight, Section.Dcoord]
    have hi : Integrable (fun z => S.X z i ^ 2) S.law := by
      simpa only [sq] using integrable_XX S i i
    rw [integral_sub (integrable_const _) hi, integral_const]
    simp
    ring
  · simp [W, h]

/-- The second equality of (linear), in ambient coordinates. -/
theorem linear_expanded (hm : S.m < 1/2) (i j : Fin N) :
    2 * (∫ z, S.X z i * S.X z j ∂S.law) =
      (2/3 : ℝ) * (1 : Matrix (Fin N) (Fin N) ℝ) i j + 1/3 * diagonal S.Dcoord i j -
      (∫ z, WPW S.A (S.X z) i j ∂S.law) +
      2 * (∫ z, r S.A (S.X z) i * S.X z j ∂S.law) := by
  rw [linear S hm i j, ← integral_W S i j, ← integral_sub (integrable_W S i j)
    (integrable_WPW S i j)]
  rfl

/-- Diagonal of (linear). -/
theorem Dcoord_eq (hm : S.m < 1/2) (i : Fin N) :
    S.Dcoord i = (∫ z, weight (S.X z) i ^ 2 * l S.A (weight (S.X z)) i ∂S.law) -
      2 * (∫ z, r S.A (S.X z) i * S.X z i ∂S.law) := by
  have h := linear_expanded S hm i i
  simp only [Matrix.one_apply_eq, diagonal_apply_eq, WPW_diag, Section.Dcoord, ← sq] at h
  unfold Section.Dcoord
  linarith only [h]

/-- Entrywise Cauchy–Schwarz, with integrability stated only for the products. -/
theorem integral_product_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable (fun z => f z ^ 2) μ) (hg : Integrable (fun z => g z ^ 2) μ)
    (hfg : Integrable (fun z => f z * g z) μ) :
    (∫ z, f z * g z ∂μ) ^ 2 ≤ (∫ z, f z ^ 2 ∂μ) * (∫ z, g z ^ 2 ∂μ) := by
  have h (t : ℝ) : 0 ≤ (∫ z, f z ^ 2 ∂μ) * (t * t) +
      (2 * (∫ z, f z * g z ∂μ)) * t + (∫ z, g z ^ 2 ∂μ) := by
    have hi : Integrable (fun z => f z ^ 2 * (t * t) + 2 * (f z * g z) * t) μ :=
      (hf.mul_const _).add ((hfg.const_mul _).mul_const _)
    rw [← integral_mul_const, ← integral_const_mul, ← integral_mul_const,
      ← integral_add (hf.mul_const _) ((hfg.const_mul _).mul_const _),
      ← integral_add hi hg]
    apply integral_nonneg
    intro z
    dsimp
    nlinarith only [sq_nonneg (f z * t + g z)]
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

theorem sum_integral_r_sq_le (hm : S.m < 1/2) :
    (∑ i, ∫ z, r S.A (S.X z) i ^ 2 ∂S.law) ≤ S.M := by
  rw [← integral_finsetSum _ (fun i _ => integrable_r_sq S hm i)]
  apply integral_mono_ae (integrable_finsetSum _ (fun i _ => integrable_r_sq S hm i))
    (S.M_integrable hm)
  filter_upwards [S.ae_open] with z hx
  exact sum_r_sq_le S.rows hx

theorem integral_rX_sq_le (hm : S.m < 1/2) (i j : Fin N) :
    3 * (∫ z, r S.A (S.X z) i * S.X z j ∂S.law) ^ 2 ≤
      ∫ z, r S.A (S.X z) i ^ 2 ∂S.law := by
  have hx : Integrable (fun z => S.X z j ^ 2) S.law := by
    simpa only [sq] using integrable_XX S j j
  have hj : (∫ z, S.X z j ^ 2 ∂S.law) ≤ 1/3 := by
    have h := S.Dcoord_nonneg j
    unfold Section.Dcoord at h
    linarith
  have h := (integral_product_sq_le (integrable_r_sq S hm i) hx (integrable_rX S hm i j)).trans
    (mul_le_mul_of_nonneg_left hj (integral_nonneg fun _ => sq_nonneg _))
  linarith only [h]

theorem sum_integral_rX_sq_le (hm : S.m < 1/2) :
    3 * (∑ i, (∫ z, r S.A (S.X z) i * S.X z i ∂S.law) ^ 2) ≤ S.M := by
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ => integral_rX_sq_le S hm i i).trans (sum_integral_r_sq_le S hm)

theorem sum_w₂l_sq_le (A : Matrix (Fin k) (Fin N) ℝ) (hx : ∀ i, |x i| < 1) :
    ∑ i, (weight x i ^ 2 * l A (weight x) i) ^ 2 ≤ Mstar A (weight x) := by
  apply le_trans _ (wlSq_le A hx)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hw := weight_nonneg (cube_sq hx) i
  have hsq : weight x i ^ 2 ≤ weight x i := by
    rw [sq]
    exact mul_le_of_le_one_right hw (weight_le_one x i)
  exact pow_le_pow_left₀ (sq_nonneg _) hsq 2

theorem sum_integral_w₂l_sq_le (hm : S.m < 1/2) :
    (∑ i, (∫ z, weight (S.X z) i ^ 2 * l S.A (weight (S.X z)) i ∂S.law) ^ 2) ≤ S.M := by
  let f (i : Fin N) (z : E (N-k)) := weight (S.X z) i ^ 2 * l S.A (weight (S.X z)) i
  have hi (i : Fin N) : Integrable (f i) S.law := integrable_w₂l S i
  have hs (i : Fin N) : Integrable (fun z => f i z ^ 2) S.law := by
    have hmeas : AEStronglyMeasurable (fun z => f i z ^ 2) S.law := by
      simp_rw [sq]
      exact (hi i).aestronglyMeasurable.mul (hi i).aestronglyMeasurable
    apply (S.M_integrable hm).mono' hmeas
    filter_upwards [S.ae_open] with z hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (f := fun a => f a z ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (sum_w₂l_sq_le S.A hx)
  have hcs (i : Fin N) : (∫ z, f i z ∂S.law) ^ 2 ≤ ∫ z, f i z ^ 2 ∂S.law := by
    simpa using integral_product_sq_le (g := fun _ => (1 : ℝ)) (hs i)
      (integrable_const _) ((hi i).mul_const 1)
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => hcs i).trans
  rw [← integral_finsetSum _ (fun i _ => hs i)]
  apply integral_mono_ae (integrable_finsetSum _ (fun i _ => hs i)) (S.M_integrable hm)
  filter_upwards [S.ae_open] with z hx
  exact sum_w₂l_sq_le S.A hx

/-- A scalar form of the triangle inequality with the optimal relative weight
for the two estimates above. -/
private theorem combine {t : ℝ} (ht : 0 < t) (he : 3 * t ^ 2 = 4) (u v : ℝ) :
    (u - 2 * v) ^ 2 ≤ (1 + t) * (u ^ 2 + t * (3 * v ^ 2)) := by
  apply le_of_mul_le_mul_left _ ht
  calc
    _ ≤ (1 + t) * (t * u ^ 2 + 4 * v ^ 2) := by
      nlinarith only [sq_nonneg (t * u + 2 * v)]
    _ = _ := by
      rw [← he]
      ring

/-- The squared Hilbert–Schmidt estimate for the paper's diagonal Q in (invweight). -/
theorem sum_Dcoord_sq_le (hm : S.m < 1/2) :
    ∑ i, S.Dcoord i ^ 2 ≤ (1 + 2 / Real.sqrt 3) ^ 2 * S.M := by
  let t := 2 / Real.sqrt 3
  let u (i : Fin N) := ∫ z, weight (S.X z) i ^ 2 * l S.A (weight (S.X z)) i ∂S.law
  let v (i : Fin N) := ∫ z, r S.A (S.X z) i * S.X z i ∂S.law
  have ht : 0 < t := by unfold t; positivity
  have he : 3 * t ^ 2 = 4 := by
    rw [show t = 2 / Real.sqrt 3 from rfl, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  calc
    _ ≤ ∑ i, (1 + t) * (u i ^ 2 + t * (3 * v i ^ 2)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Dcoord_eq S hm i]
      exact combine ht he (u i) (v i)
    _ = (1 + t) * ((∑ i, u i ^ 2) + t * (3 * ∑ i, v i ^ 2)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (1 + t) * (S.M + t * S.M) :=
      mul_le_mul_of_nonneg_left (add_le_add (sum_integral_w₂l_sq_le S hm)
        (mul_le_mul_of_nonneg_left (sum_integral_rX_sq_le S hm) ht.le)) (by positivity)
    _ = (1 + 2 / Real.sqrt 3) ^ 2 * S.M := by unfold t; ring

theorem sqrt_sum_Dcoord_sq_le (hm : S.m < 1/2) :
    Real.sqrt (∑ i, S.Dcoord i ^ 2) ≤ (1 + 2 / Real.sqrt 3) * Real.sqrt S.M := by
  apply (Real.sqrt_le_sqrt (sum_Dcoord_sq_le S hm)).trans_eq
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- The ambient covariance C is obtained by transporting the coordinate covariance
through the orthonormal section frame. -/
theorem ambient_cov_entry (i j : Fin N) :
    (S.Q * S.cov * S.Qᵀ) i j = ∫ z, S.X z i * S.X z j ∂S.law := by
  let f (a b : Fin (N-k)) (z : E (N-k)) := S.Q i a * (z a * z b) * S.Q j b
  have hi (a b : Fin (N-k)) : Integrable (f a b) S.law :=
    S.integral_continuous (by unfold f; fun_prop)
  have hc (a b : Fin (N-k)) : S.cov a b = ∫ z, z a * z b ∂S.law := by
    rw [S.law_integral]
    rfl
  have he (z : E (N-k)) : S.X z i * S.X z j = ∑ b, ∑ a, f a b z := by
    rw [← S.Q_apply]
    simp only [mulVec, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    change S.Q i a * z a * (S.Q j b * z b) = _
    unfold f
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ fun a _ => hi a b)]
  simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ (fun a _ => hi a b)]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold f
  rw [integral_mul_const, integral_const_mul, hc]

/-- Matrix form of (linear). Here S.Q is the frame and diagonal S.Dcoord is
the diagonal matrix called Q in the paper. -/
theorem linear_matrix (hm : S.m < 1/2) :
    (2 : ℝ) • (S.Q * S.cov * S.Qᵀ) =
      (2/3 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) + (1/3 : ℝ) • diagonal S.Dcoord -
      Matrix.of (fun i j => ∫ z, WPW S.A (S.X z) i j ∂S.law) +
      (2 : ℝ) • Matrix.of (fun i j => ∫ z, r S.A (S.X z) i * S.X z j ∂S.law) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, Matrix.of_apply,
    ambient_cov_entry]
  exact linear_expanded S hm i j

end CubeSections.LinearIdentity

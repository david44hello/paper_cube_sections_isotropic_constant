-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
public import CubeSections.MomentTest
public import CubeSections.Weighted
@[expose] public section
noncomputable section
namespace CubeSections.AW

open Matrix MeasureTheory Tangent MomentTest
open scoped Matrix ContDiff

variable {N k : ℕ} (S : Section N k)

/-- The uncorrected weighted normal projection, averaged entry by entry. -/
def M₀ : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => ∫ z, weight (S.X z) i * S.P i j * weight (S.X z) j ∂S.law

/-- The error matrix in (det-AW), with the coordinate error of (det-test). -/
def F : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => ∫ z, err S.A (S.X z) i * S.P i j * err S.A (S.X z) j ∂S.law

theorem P₀_psd : S.P.PosSemidef := by
  simpa [Section.P] using Matrix.posSemidef_conjTranspose_mul_self S.A

theorem integrable_F_entry (hm : S.m < 1/2) (i j : Fin N) :
    Integrable (fun z => err S.A (S.X z) i * S.P i j * err S.A (S.X z) j) S.law := by
  have h : Integrable (fun z => err S.A (S.X z) i * err S.A (S.X z) j) S.law := by
    apply ((integrable_err_sq S hm i).add (integrable_err_sq S hm j)).mono'
      ((integrable_err S hm i).aestronglyMeasurable.mul
        (integrable_err S hm j).aestronglyMeasurable)
    filter_upwards with z
    rw [Real.norm_eq_abs, Pi.add_apply, Pi.mul_apply, abs_le]
    constructor <;> nlinarith only [sq_nonneg (err S.A (S.X z) i + err S.A (S.X z) j),
      sq_nonneg (err S.A (S.X z) i - err S.A (S.X z) j)]
  simp_rw [mul_right_comm _ (S.P i j)]
  exact h.mul_const (S.P i j)

theorem integrable_M₀_entry (i j : Fin N) :
    Integrable (fun z => weight (S.X z) i * S.P i j * weight (S.X z) j) S.law := by
  have hx := S.X_cont
  apply S.integral_continuous
  unfold weight
  fun_prop

/-- The diagonal of F uses the individual leverage scores. -/
theorem F_trace :
    (F S).trace = ∑ i, S.ρ i * ∫ z, err S.A (S.X z) i ^ 2 ∂S.law := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [F, diag_apply, of_apply, Section.ρ, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  ring

theorem F_trace_le_second (hm : S.m < 1/2) :
    (F S).trace ≤ S.m * ∫ z, ∑ i, err S.A (S.X z) i ^ 2 ∂S.law := by
  rw [F_trace, integral_finsetSum _ (fun i _ => integrable_err_sq S hm i), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (S.ρ_le_m i)
    (integral_nonneg fun _ => sq_nonneg _)

theorem F_trace_le {m₀ : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    (F S).trace ≤ 10 * (2 / (1 - Real.sqrt (2*m₀)))^2 * (S.m * S.δ) := by
  refine (F_trace_le_second S (hm.trans_lt h₀)).trans ?_
  rw [mul_left_comm _ S.m]
  exact mul_le_mul_of_nonneg_left (err_second_uniform S hm h₀) S.m_pos.le

section Average

variable (d : E (N-k) → Fin N → ℝ)
  (hi : ∀ i j, Integrable (fun z => d z i * S.P i j * d z j) S.law)

theorem form_sum (u v : Fin N → ℝ) :
    (u * v) ⬝ᵥ (S.P *ᵥ (u * v)) =
      ∑ i, ∑ j, v i * (u i * S.P i j * u j) * v j := by
  simp only [dotProduct, mulVec, Pi.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

include hi in
theorem integrable_form (v : Fin N → ℝ) :
    Integrable (fun z => (d z * v) ⬝ᵥ (S.P *ᵥ (d z * v))) S.law := by
  simp_rw [form_sum]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((hi i j).const_mul (v i)).mul_const (v j)

include hi in
theorem form_integral (v : Fin N → ℝ) :
    v ⬝ᵥ ((Matrix.of fun i j => ∫ z, d z i * S.P i j * d z j ∂S.law) *ᵥ v) =
      ∫ z, (d z * v) ⬝ᵥ (S.P *ᵥ (d z * v)) ∂S.law := by
  simp_rw [form_sum]
  have ht (i j : Fin N) := ((hi i j).const_mul (v i)).mul_const (v j)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => ht i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => ht i j)]
  rw [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [of_apply, integral_mul_const, integral_const_mul, mul_assoc]

include hi in
theorem form_psd :
    (Matrix.of fun i j => ∫ z, d z i * S.P i j * d z j ∂S.law).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext i j
    have hs : S.P j i = S.P i j := congrFun (congrFun S.projection_symm i) j
    simp only [transpose_apply, of_apply, hs]
    apply integral_congr_ae
    filter_upwards with z
    ring
  intro v
  rw [star_trivial, form_integral S d hi]
  exact integral_nonneg fun _ => quad_nonneg (P₀_psd S) _

end Average

theorem M₀_quad (v : Fin N → ℝ) :
    v ⬝ᵥ (M₀ S *ᵥ v) =
      ∫ z, (weight (S.X z) * v) ⬝ᵥ (S.P *ᵥ (weight (S.X z) * v)) ∂S.law :=
  form_integral S (fun z => weight (S.X z)) (integrable_M₀_entry S) v

theorem F_quad (hm : S.m < 1/2) (v : Fin N → ℝ) :
    v ⬝ᵥ (F S *ᵥ v) =
      ∫ z, (err S.A (S.X z) * v) ⬝ᵥ (S.P *ᵥ (err S.A (S.X z) * v)) ∂S.law :=
  form_integral S (fun z => err S.A (S.X z)) (integrable_F_entry S hm) v

theorem P₀_form (u v : Fin N → ℝ) :
    u ⬝ᵥ (S.P *ᵥ v) = (S.A *ᵥ u) ⬝ᵥ (S.A *ᵥ v) := by
  rw [Section.P, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]

/-- The quadratic form of M₀ is the expected squared length of AWv. -/
theorem M₀_quad_AW (v : Fin N → ℝ) :
    v ⬝ᵥ (M₀ S *ᵥ v) = ∫ z, (S.A *ᵥ (weight (S.X z) * v)) ⬝ᵥ
      (S.A *ᵥ (weight (S.X z) * v)) ∂S.law := by
  simp_rw [M₀_quad, P₀_form]

theorem F_quad_A (hm : S.m < 1/2) (v : Fin N → ℝ) :
    v ⬝ᵥ (F S *ᵥ v) = ∫ z, (S.A *ᵥ (err S.A (S.X z) * v)) ⬝ᵥ
      (S.A *ᵥ (err S.A (S.X z) * v)) ∂S.law := by
  simp_rw [F_quad S hm, P₀_form]

theorem M₀_psd : (M₀ S).PosSemidef :=
  form_psd S (fun z => weight (S.X z)) (integrable_M₀_entry S)

theorem F_psd (hm : S.m < 1/2) : (F S).PosSemidef :=
  form_psd S (fun z => err S.A (S.X z)) (integrable_F_entry S hm)

/-! The field in (det-test) and its coordinate derivatives. -/

/-- Since `S.P = S.Aᵀ * S.A`, this is `vᵢ aᵢᵀ A W v`. -/
def test (v : Fin N → ℝ) (i : Fin N) (x : Fin N → ℝ) : ℝ :=
  v i * (S.P *ᵥ (weight x * v)) i

def dtest (v : Fin N → ℝ) (i : Fin N) (x : Fin N → ℝ) (j : Fin N) : ℝ :=
  v i * (S.P i j * (-2 * x j * v j))

theorem smooth_test (v : Fin N → ℝ) (i : Fin N) : ContDiff ℝ ∞ (test S v i) := by
  unfold test
  simp only [mulVec, dotProduct, Pi.mul_apply, weight]
  refine contDiff_const.mul (ContDiff.sum fun j _ => contDiff_const.mul ?_)
  exact (contDiff_const.sub ((contDiff_apply ℝ (fun _ : Fin N => ℝ) j).pow 2)).mul
    contDiff_const

theorem hasDerivAt_test (v : Fin N → ℝ) (i : Fin N) (x : Fin N → ℝ) (j : Fin N) :
    HasDerivAt (fun t => test S v i (coordLine x j t)) (dtest S v i x j) 0 := by
  have hd : HasDerivAt (fun t => ∑ b, S.P i b * (weight (coordLine x j t) b * v b))
      (∑ b, S.P i b * ((-2 * x b * v b) * (1 : Matrix (Fin N) (Fin N) ℝ) j b)) 0 := by
    refine HasDerivAt.fun_sum fun b _ => ?_
    have hw : HasDerivAt (fun t : ℝ => (1 - t ^ 2) * v b) (-2 * x b * v b) (x b) := by
      apply (((hasDerivAt_pow 2 (x b)).const_sub 1).mul_const (v b)).congr_deriv
      ring
    exact ((hw.comp_of_eq 0 (hasDerivAt_coordLine x j b) (by simp)).const_mul _)
  simpa only [test, dtest, mulVec, dotProduct, Pi.mul_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using hd.const_mul (v i)

theorem sum_test (v : Fin N → ℝ) (hv : S.A *ᵥ v = 0) (x : Fin N → ℝ) :
    (∑ i, (1 - 3 * x i ^ 2) * test S v i x) =
      3 * ((weight x * v) ⬝ᵥ (S.P *ᵥ (weight x * v))) := by
  have hp : S.P *ᵥ v = 0 := by
    rw [Section.P, ← mulVec_mulVec, hv, mulVec_zero]
  have hz : v ⬝ᵥ (S.P *ᵥ (weight x * v)) = 0 := by
    rw [Weighted.quadratic_symm (P₀_psd S), hp, dotProduct_zero]
  calc
    _ = 3 * ((weight x * v) ⬝ᵥ (S.P *ᵥ (weight x * v))) -
        2 * (v ⬝ᵥ (S.P *ᵥ (weight x * v))) := by
      rw [dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [test, Pi.mul_apply, weight]
      ring
    _ = _ := by rw [hz, mul_zero, sub_zero]

theorem sum_err_test (v x : Fin N → ℝ) :
    (∑ i, err S.A x i * test S v i x) =
      (err S.A x * v) ⬝ᵥ (S.P *ᵥ (weight x * v)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [test, Pi.mul_apply, mul_assoc]

/-- The Schur quadratic form occurring in the differentiated term. -/
def schur (v x : Fin N → ℝ) : ℝ :=
  (x * v) ⬝ᵥ ((B S.A (weight x) ⊙ S.P) *ᵥ (x * v))

theorem sum_dtest (v x : Fin N → ℝ) :
    (∑ i, x i * (B S.A (weight x) *ᵥ dtest S v i x) i) = -2 * schur S v x := by
  simp only [schur, dtest, mulVec, dotProduct, Pi.mul_apply, hadamard_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem schur_nonneg (v x : Fin N → ℝ) (hx : ∀ i, |x i| < 1) :
    0 ≤ schur S v x :=
  quad_nonneg ((B_psd (open_cube_posDef S.rows hx).isUnit
    (weight_nonneg (Cutoff.cube_sq hx))).hadamard (P₀_psd S)) _

theorem schur_le (v x : Fin N → ℝ) (hx : ∀ i, |x i| < 1) :
    schur S v x ≤ S.m * (v ⬝ᵥ v) := by
  have hB : (1 - B S.A (weight x)).PosSemidef :=
    Weighted.tangent_le_one (P_symm S.A (weight x))
      (PWP (open_cube_posDef S.rows hx).isUnit) (weight_nonneg (Cutoff.cube_sq hx))
      (weight_le_one x)
  refine (quad_le (Weighted.schur_diagonal hB (P₀_psd S)) (x * v)).trans ?_
  rw [Weighted.diagonal_action, dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change x i * v i * (S.ρ i * (x i * v i)) ≤ S.m * (v i * v i)
  calc
    _ = S.ρ i * x i ^ 2 * (v i * v i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (S.ρ_nonneg i) (Cutoff.cube_sq hx i)).trans (S.ρ_le_m i))
      (mul_self_nonneg _)

/-! Sum the smooth tests before applying any estimate. -/

theorem integrable_dtest (v : Fin N → ℝ) (i : Fin N) :
    Integrable (fun z => S.X z i * (B S.A (weight (S.X z)) *ᵥ dtest S v i (S.X z)) i)
      S.law :=
  integrable_derivative S i (continuous_dg (smooth_test S v i) (hasDerivAt_test S v i))

theorem integrable_schur (v : Fin N → ℝ) :
    Integrable (fun z => schur S v (S.X z)) S.law := by
  have hi := integrable_finsetSum Finset.univ (fun i _ => integrable_dtest S v i)
  simp_rw [sum_dtest] at hi
  apply (hi.const_mul (-1/2 : ℝ)).congr
  filter_upwards with z
  ring

theorem integrable_mixed (hm : S.m < 1/2) (v : Fin N → ℝ) :
    Integrable (fun z => (err S.A (S.X z) * v) ⬝ᵥ (S.P *ᵥ (weight (S.X z) * v))) S.law := by
  simp_rw [← sum_err_test S v]
  exact integrable_finsetSum _ fun i _ =>
    integrable_err_mul S hm i (smooth_test S v i).continuous

/-- Exact identity obtained from the coordinate tests, on the kernel of A. -/
theorem det_AW_identity (hm : S.m < 1/2) (v : Fin N → ℝ) (hv : S.A *ᵥ v = 0) :
    3 * (v ⬝ᵥ (M₀ S *ᵥ v)) =
      (∫ z, (err S.A (S.X z) * v) ⬝ᵥ (S.P *ᵥ (weight (S.X z) * v)) ∂S.law) +
      2 * ∫ z, schur S v (S.X z) ∂S.law := by
  have h := MomentTest.det_test_sum S hm (smooth_test S v) (hasDerivAt_test S v)
  simp_rw [sum_test S v hv, sum_err_test, sum_dtest] at h
  rw [integral_const_mul, integral_const_mul] at h
  rw [M₀_quad]
  linarith only [h]

theorem integral_schur_le (v : Fin N → ℝ) :
    (∫ z, schur S v (S.X z) ∂S.law) ≤ S.m * (v ⬝ᵥ v) := by
  have h := integral_mono_ae (integrable_schur S v) (integrable_const (S.m * (v ⬝ᵥ v)))
    (S.ae_open.mono fun z hx => schur_le S v (S.X z) hx)
  rwa [integral_const, probReal_univ, one_smul] at h

theorem mixed_le (hm : S.m < 1/2) (v : Fin N → ℝ) :
    2 * (∫ z, (err S.A (S.X z) * v) ⬝ᵥ (S.P *ᵥ (weight (S.X z) * v)) ∂S.law) ≤
      v ⬝ᵥ (F S *ᵥ v) + v ⬝ᵥ (M₀ S *ᵥ v) := by
  have he := integrable_form S (fun z => err S.A (S.X z)) (integrable_F_entry S hm) v
  have hw := integrable_form S (fun z => weight (S.X z)) (integrable_M₀_entry S) v
  rw [F_quad S hm, M₀_quad, ← integral_add he hw, ← integral_const_mul]
  apply integral_mono ((integrable_mixed S hm v).const_mul _) (he.add hw)
  intro z
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0 : ℝ) ≤ 2)).trans
    (Weighted.quadratic_young (P₀_psd S) _ _)

/-- Absorb the mixed term, retaining the separate coefficients of both errors. -/
theorem det_AW_separate (hm : S.m < 1/2) (v : Fin N → ℝ) (hv : S.A *ᵥ v = 0) :
    5 * (v ⬝ᵥ (M₀ S *ᵥ v)) ≤ 4 * (S.m * (v ⬝ᵥ v)) + v ⬝ᵥ (F S *ᵥ v) := by
  linarith only [det_AW_identity S hm v hv, mixed_le S hm v, integral_schur_le S v]

/-- Equation (det-AW) with a dimension-independent constant. -/
theorem det_AW {m₀ : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2)
    (v : Fin N → ℝ) (hv : S.A *ᵥ v = 0) :
    v ⬝ᵥ (M₀ S *ᵥ v) ≤ 4/5 * (S.m * (v ⬝ᵥ v) + v ⬝ᵥ (F S *ᵥ v)) := by
  linarith only [det_AW_separate S (hm.trans_lt h₀) v hv, quad_nonneg (F_psd S (hm.trans_lt h₀)) v]

end CubeSections.AW

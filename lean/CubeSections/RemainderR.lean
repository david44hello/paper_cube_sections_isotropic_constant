-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
public import CubeSections.ReferenceField
public import CubeSections.UniformReplace
public import CubeSections.Inertia

@[expose] public section
noncomputable section
namespace CubeSections.RemainderR

open Matrix MeasureTheory Tangent Cutoff LinearIdentity
open scoped Matrix ContDiff

/-! §8, (det-r) and (det-r-matrix), under the probability law of the section.

* `det_r` and `det_r_diag` are the squared-error estimates in ambient coordinates.
  `det_r_norm` and `det_r_Q` express these in Euclidean and Frobenius norms.
* `weighted_linear` applies the cutoff identity to the field B eᵢ wᵢ xⱼ.
  `det_r_matrix` uses the same entrywise integrals as `LinearIdentity.linear_matrix`.
* `det_r_matrix_b` and `det_r_matrix_WB` bound the two errors in that identity.
  All uniform constants are functions of the upper bound m₀ alone.
-/

variable {N k : ℕ} {A : Matrix (Fin k) (Fin N) ℝ} {x : Fin N → ℝ}

def alpha (m₀ : ℝ) := 2 / (1 - Real.sqrt (2*m₀))

def discConstant (m₀ : ℝ) := 2 * (alpha m₀ + 1/2)^2

def rConstant (m₀ : ℝ) := 2 * (discConstant m₀ + ReferenceField.energyConstant m₀)

/-- The error in the first approximation to r. -/
def rError (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (i : Fin N) :=
  r A x i - 3/2 * rho A i * weight x i * x i

theorem r_apply (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (i : Fin N) :
    r A x i = weight x i * (l A (weight x) i * x i) - weight x i * Y A x i := by
  simp only [r, B, sub_mulVec, ← mulVec_mulVec, Pi.sub_apply, Y, first, W, L,
    mulVec_diagonal]

private theorem sq_sub_bound (u v : ℝ) :
    (u - v)^2 ≤ 2 * (u^2 + v^2) := by
  linarith only [sq_nonneg (u + v)]

private theorem weighted_sq {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (a : ℝ) :
    (w * a)^2 ≤ w * a^2 := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by rw [sq]; exact mul_le_of_le_one_right hw hw')
    (sq_nonneg _)

private theorem mul_sq_le {u : ℝ} (hu : u^2 ≤ 1) (a : ℝ) :
    (a * u)^2 ≤ a^2 := by
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) hu

theorem sum_rError_sq_le (A : Matrix (Fin k) (Fin N) ℝ) (hx : ∀ i, |x i| < 1) :
    ∑ i, rError A x i ^ 2 ≤ 2 * (InverseWeight.discrepancy A (weight x) +
      ∑ i, weight x i * Y A x i ^ 2) := by
  unfold InverseWeight.discrepancy
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hw := weight_nonneg (cube_sq hx) i
  have hw' := weight_le_one x i
  have he : rError A x i =
      weight x i * ((l A (weight x) i - 3/2 * rho A i) * x i) - weight x i * Y A x i := by
    rw [rError, r_apply]
    ring
  rw [he]
  exact (sq_sub_bound _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add ((weighted_sq hw hw' _).trans
      (mul_le_mul_of_nonneg_left (mul_sq_le (cube_sq hx i) _) hw))
      (weighted_sq hw hw' _)) (by norm_num))

private theorem integrable_sq_of_sum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {f : Ω → ι → ℝ} {g : Ω → ℝ}
    (hg : Integrable g μ) (hm : ∀ i, AEStronglyMeasurable (fun z => f z i) μ)
    (hb : ∀ᵐ z ∂μ, ∑ i, f z i ^ 2 ≤ g z) (i : ι) :
    Integrable (fun z => f z i ^ 2) μ := by
  refine hg.mono' (by simp only [sq]; exact (hm i).mul (hm i)) ?_
  filter_upwards [hb] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (Finset.single_le_sum (f := fun j => f z j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans hz

variable (S : Section N k)

theorem measurable_r (i : Fin N) :
    AEStronglyMeasurable (fun z => r S.A (S.X z) i) S.law :=
  ae_meas S.measurable_X (ae_unit S) (f := fun x => r S.A x i)
    fun x hu => (contDiffAt_pi.mp (smooth_field hu (smooth_first x hu)) i).continuousAt

theorem measurable_rError (i : Fin N) :
    AEStronglyMeasurable (fun z => rError S.A (S.X z) i) S.law := by
  have hx := S.X_cont
  exact (measurable_r S i).sub
    (show Continuous (fun z => 3/2 * rho S.A i * weight (S.X z) i * S.X z i)
      by unfold weight; fun_prop).aestronglyMeasurable

theorem integrable_rError_sq (ht : S.m < 1/2) (i : Fin N) :
    Integrable (fun z => rError S.A (S.X z) i ^ 2) S.law :=
  integrable_sq_of_sum (f := fun z => rError S.A (S.X z))
    (((S.discrepancy_integrable ht).fun_add (ReferenceField.integrable_Y_sq S ht)).const_mul 2)
    (measurable_rError S) (S.ae_open.mono fun _ hx => sum_rError_sq_le S.A hx) i

theorem integrable_SLx_sq (ht : S.m < 1/2) :
    Integrable (fun z => ∑ a,
      (Tangent.S S.A (weight (S.X z)) *ᵥ first S.A (S.X z)) a ^ 2) S.law := by
  apply (ReferenceField.integrable_Y_sq S ht).congr
  filter_upwards [ReferenceField.ae_unit S, ReferenceField.ae_nonneg S] with z hu hw
  exact ReferenceField.Y_sq_eq_SLx hu hw

/-- First estimate in (det-r). The squared length is the sum over ambient coordinates. -/
theorem det_r {m₀ : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    (∫ z, ∑ i, (r S.A (S.X z) i - 3/2 * S.ρ i * weight (S.X z) i * S.X z i)^2
      ∂S.law) ≤ rConstant m₀ * S.m * S.δ := by
  have ht := hm.trans_lt h₀
  have hd := S.discrepancy_integrable ht
  have hs := integrable_SLx_sq S ht
  refine (integral_mono_ae
    (integrable_finsetSum _ (fun i _ => integrable_rError_sq S ht i))
    ((hd.fun_add hs).const_mul 2) ?_).trans ?_
  · filter_upwards [S.ae_open, ReferenceField.ae_unit S, ReferenceField.ae_nonneg S]
      with z hx hu hw
    rw [← ReferenceField.Y_sq_eq_SLx hu hw]
    exact sum_rError_sq_le S.A hx
  · rw [integral_const_mul, integral_add hd hs]
    refine (mul_le_mul_of_nonneg_left (add_le_add (S.discrepancy_uniform hm h₀)
      (ReferenceField.smallmixed_SLx S hm h₀)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    unfold rConstant discConstant alpha
    ring

/-- Scalar polynomial left over after freezing both copies of the inverse diagonal. -/
def moment (t : ℝ) := (1 - t^2)^2 - 2 * ((1 - t^2) * t * t)

theorem mean_moment : CubeSections.mean moment = 4/15 := by
  change Inertia.mean moment = _
  convert Inertia.mean_poly 1 (-4) 3 0 using 1
  · congr 1
    funext t
    unfold moment
    ring
  · norm_num

theorem abs_moment_le {t : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 1) : |moment t| ≤ 1 := by
  have hw : 0 ≤ 1 - t^2 := by nlinarith [ht.1, ht.2]
  rw [moment, abs_le]
  constructor
  · linarith only [sq_nonneg (3 * t^2 - 2)]
  · linarith only [mul_nonneg hw (sq_nonneg t), sq_nonneg t]

theorem marginal_moment (i : Fin N) :
    |(∫ z, moment (S.X z i) ∂S.law) - 4/15| ≤ 2 * S.Dcoord i := by
  rw [← mean_moment, ← mul_one (2 : ℝ)]
  exact S.marginal_error (by unfold moment; fun_prop) (fun _ ht => abs_moment_le ht) i

def diagError (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (i : Fin N) :=
  weight x i ^ 2 * l A (weight x) i - 2 * (r A x i * x i) -
    3/2 * rho A i * moment (x i)

theorem diagError_eq (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (i : Fin N) :
    diagError A x i = weight x i ^ 2 * (l A (weight x) i - 3/2 * rho A i) -
      2 * (rError A x i * x i) := by
  simp only [diagError, moment, rError, weight]
  ring

theorem sum_diagError_sq_le (A : Matrix (Fin k) (Fin N) ℝ) (hx : ∀ i, |x i| < 1) :
    ∑ i, diagError A x i ^ 2 ≤ 2 * InverseWeight.discrepancy A (weight x) +
      8 * ∑ i, rError A x i ^ 2 := by
  unfold InverseWeight.discrepancy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hw := weight_nonneg (cube_sq hx) i
  have hw' := weight_le_one x i
  have hs : weight x i ^ 2 ≤ weight x i := by rw [sq]; exact mul_le_of_le_one_right hw hw'
  have h₁ := (weighted_sq (sq_nonneg _) (hs.trans hw')
    (l A (weight x) i - 3/2 * rho A i)).trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
  have h₂ := mul_sq_le (cube_sq hx i) (rError A x i)
  rw [diagError_eq]
  refine (sq_sub_bound _ _).trans ?_
  linarith only [h₁, h₂]

theorem integrable_diagError (ht : S.m < 1/2) (i : Fin N) :
    Integrable (fun z => diagError S.A (S.X z) i) S.law := by
  have hx := S.X_cont
  have hi : Integrable (fun z => moment (S.X z i)) S.law :=
    S.integral_continuous (by unfold moment; fun_prop)
  exact ((integrable_w₂l S i).sub ((integrable_rX S ht i i).const_mul 2)).sub
    (hi.const_mul _)

theorem integral_diagError (ht : S.m < 1/2) (i : Fin N) :
    (∫ z, diagError S.A (S.X z) i ∂S.law) =
      S.Dcoord i - 3/2 * S.ρ i * ∫ z, moment (S.X z i) ∂S.law := by
  have hx := S.X_cont
  have hi : Integrable (fun z => moment (S.X z i)) S.law :=
    S.integral_continuous (by unfold moment; fun_prop)
  unfold diagError
  rw [integral_sub ((integrable_w₂l S i).sub' ((integrable_rX S ht i i).const_mul 2))
    (hi.const_mul _), integral_sub (integrable_w₂l S i) ((integrable_rX S ht i i).const_mul 2),
    integral_const_mul, integral_const_mul, Dcoord_eq S ht]
  rfl

private theorem sq_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hi : Integrable f μ)
    (hs : Integrable (fun z => f z ^ 2) μ) :
    (∫ z, f z ∂μ) ^ 2 ≤ ∫ z, f z ^ 2 ∂μ := by
  simpa using integral_product_sq_le (g := fun _ => (1 : ℝ)) hs
    (integrable_const _) (hi.mul_const 1)

/-- Jensen's inequality summed over a finite family with a single common majorant. -/
private theorem sum_sq_integral_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ι → ℝ} {g : Ω → ℝ}
    (hg : Integrable g μ) (hi : ∀ i, Integrable (fun z => f z i) μ)
    (hb : ∀ᵐ z ∂μ, ∑ i, f z i ^ 2 ≤ g z) :
    ∑ i, (∫ z, f z i ∂μ) ^ 2 ≤ ∫ z, g z ∂μ := by
  have hs := integrable_sq_of_sum hg (fun i => (hi i).aestronglyMeasurable) hb
  refine (Finset.sum_le_sum fun i _ => sq_integral_le (hi i) (hs i)).trans ?_
  rw [← integral_finsetSum _ (fun i _ => hs i)]
  exact integral_mono_ae (integrable_finsetSum _ (fun i _ => hs i)) hg hb

theorem sum_integral_diagError_sq {m₀ : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    ∑ i, (∫ z, diagError S.A (S.X z) i ∂S.law) ^ 2 ≤
      (2 * discConstant m₀ + 8 * rConstant m₀) * S.m * S.δ := by
  have ht := hm.trans_lt h₀
  have hd := S.discrepancy_integrable ht
  have hr := integrable_finsetSum Finset.univ (fun i _ => integrable_rError_sq S ht i)
  refine (sum_sq_integral_le (f := fun z => diagError S.A (S.X z))
    ((hd.const_mul 2).fun_add (hr.const_mul 8)) (integrable_diagError S ht)
    (S.ae_open.mono fun _ hx => sum_diagError_sq_le S.A hx)).trans ?_
  rw [integral_add (hd.const_mul _) (hr.const_mul _), integral_const_mul, integral_const_mul]
  have hr' : (∫ z, ∑ i, rError S.A (S.X z) i ^ 2 ∂S.law) ≤ rConstant m₀ * S.m * S.δ :=
    det_r S hm h₀
  have hd' : (∫ z, InverseWeight.discrepancy S.A (weight (S.X z)) ∂S.law) ≤
      discConstant m₀ * S.m * S.δ := S.discrepancy_uniform hm h₀
  linarith only [hd', hr']

def qConstant (m₀ : ℝ) := (1 + 2 / Real.sqrt 3)^2 * (alpha m₀)^2

def diagConstant (m₀ : ℝ) :=
  2 * (2 * discConstant m₀ + 8 * rConstant m₀) + 18 * qConstant m₀

theorem rho_sq_le_m (ht : S.m < 1/2) (i : Fin N) : S.ρ i ^ 2 ≤ S.m := by
  have h := S.ρ_le_m i
  rw [sq]
  exact (mul_le_of_le_one_right (S.ρ_nonneg i) (by linarith only [h, ht])).trans h

theorem M_uniform {m₀ : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    S.M ≤ (alpha m₀)^2 * S.δ :=
  S.M_le_uniform hm h₀ (sum_Dcoord_sq_le S (hm.trans_lt h₀))

theorem sum_rho_sq_D_sq {m₀ : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    ∑ i, S.ρ i ^ 2 * S.Dcoord i ^ 2 ≤ qConstant m₀ * S.m * S.δ := by
  have ht := hm.trans_lt h₀
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (S.inverse_weight ht).2.2 2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), mul_pow,
    Real.sq_sqrt S.M_nonneg] at h
  calc
    _ ≤ S.m * ∑ i, S.Dcoord i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (rho_sq_le_m S ht i)
        (sq_nonneg _)
    _ ≤ S.m * ((1 + 2 / Real.sqrt 3)^2 * ((alpha m₀)^2 * S.δ)) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (M_uniform S hm h₀)
        (sq_nonneg _))) S.m_pos.le
    _ = _ := by unfold qConstant; ring

theorem Dcoord_error_sq (ht : S.m < 1/2) (i : Fin N) :
    (S.Dcoord i - 2/5 * S.ρ i)^2 ≤
      2 * (∫ z, diagError S.A (S.X z) i ∂S.law)^2 +
      18 * (S.ρ i ^ 2 * S.Dcoord i ^ 2) := by
  let u := (∫ z, moment (S.X z i) ∂S.law) - 4/15
  have h : u^2 ≤ (2 * S.Dcoord i)^2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg u) (marginal_moment S i) 2
  have he : S.Dcoord i - 2/5 * S.ρ i =
      (∫ z, diagError S.A (S.X z) i ∂S.law) - (-(3/2 * S.ρ i * u)) := by
    rw [integral_diagError S ht]
    unfold u
    ring
  rw [he]
  refine (sq_sub_bound _ _).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (S.ρ i))]

/-- Second estimate in (det-r), in coordinates. -/
theorem det_r_diag {m₀ : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    ∑ i, (S.Dcoord i - 2/5 * S.ρ i)^2 ≤ diagConstant m₀ * S.m * S.δ := by
  refine (Finset.sum_le_sum fun i _ => Dcoord_error_sq S (hm.trans_lt h₀) i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold diagConstant
  linarith only [sum_integral_diagError_sq S hm h₀, sum_rho_sq_D_sq S hm h₀]

open scoped Matrix.Norms.Frobenius in
/-- Hilbert–Schmidt version of the estimate for Q. -/
theorem det_r_Q {m₀ : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    ‖diagonal S.Dcoord - (2/5 : ℝ) • diagonal S.ρ‖^2 ≤ diagConstant m₀ * S.m * S.δ := by
  have he : diagonal S.Dcoord - (2/5 : ℝ) • diagonal S.ρ =
      diagonal (fun i => S.Dcoord i - 2/5 * S.ρ i) := by
    ext i j
    by_cases h : i = j
    · subst j; simp
    · simp [h]
  rw [he, Weighted.frobenius_diagonal_sq]
  exact det_r_diag S hm h₀

/-! The weighted test for (det-r-matrix). -/

/-- The vector W r + W² L x. -/
def correction (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (i : Fin N) :=
  weight x i * r A x i + weight x i ^ 2 * l A (weight x) i * x i

def b (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (i : Fin N) :=
  rError A x i + 3/4 * rho A i * correction A x i

def weightedTest (i j : Fin N) (x : Fin N → ℝ) : Fin N → ℝ :=
  Pi.single i (weight x i * x j)

theorem smooth_weightedTest (i j : Fin N) (x : Fin N → ℝ) :
    ContDiffAt ℝ ∞ (weightedTest i j) x := by
  apply contDiffAt_pi.mpr
  intro a
  by_cases h : a = i
  · subst a
    simp only [weightedTest, Pi.single_eq_same]
    exact (contDiffAt_pi.mp (smooth_weight x) i).mul (contDiffAt_pi.mp
      (contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := x)) j)
  · simp only [weightedTest, Pi.single_eq_of_ne h]
    exact contDiffAt_const

theorem cross_weightedTest (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (i j : Fin N) :
    cross A (weightedTest i j) x = weight x i * (r A x i * x j) := by
  rw [cross, field, weightedTest, dotProduct_mulVec, ← mulVec_transpose, B_symm,
    dotProduct_single, mul_left_comm]
  rfl

theorem div_weightedTest (hu : IsUnit (U A (weight x))) (hk : A *ᵥ x = 0) (i j : Fin N) :
    coordDiv (field A (weightedTest i j)) x =
      weight x i * B A (weight x) i j - 4 * (weight x i * x i * x j) +
        2 * (correction A x i * x j) := by
  let dv : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun a c =>
    if c = i then ((if a = i then -2 * x i * x j else 0) +
      (if a = j then weight x i else 0)) else 0
  have hd (a c : Fin N) : HasDerivAt (fun t => weightedTest i j (coordLine x a t) c)
      (dv a c) 0 := by
    by_cases hc : c = i
    · subst c
      have hw : HasDerivAt (fun t => weight (coordLine x a t) i)
          (-2 * x i * (if a = i then 1 else 0)) 0 := by
        simpa only [ReferenceField.axis_eq, weight, Weighted.weights] using Weighted.weight_axis_deriv x a i
      simpa [weightedTest, dv, Matrix.one_apply, mul_ite, ite_mul] using
        hw.fun_mul (hasDerivAt_coordLine x a j)
    · simp only [weightedTest, Pi.single_eq_of_ne hc, dv, of_apply, ite_eq_right hc]
      exact hasDerivAt_const _ _
  have ht : ∑ a, ∑ c, B A (weight x) a c * dv a c =
      B A (weight x) i i * (-2 * x i * x j) + B A (weight x) i j * weight x i := by
    have hs : B A (weight x) j i = B A (weight x) i j :=
      congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M i j) (B_symm A (weight x))
    simp [dv, mul_ite, mul_add, Finset.sum_add_distrib, hs]
  have hc : (L A (weight x) *ᵥ x) ⬝ᵥ (B A (weight x) *ᵥ weightedTest i j x) =
      weight x i * (r A x i * x j) := cross_weightedTest _ _ _ _
  rw [coordDiv_field (dv := dv) hu hd, fieldDiv_eq hk, hc, ht, B_diag, weightedTest,
    dotProduct_single, correction]
  ring

theorem top_weight (i : Fin N) :
    MemLp (fun z => weight (S.X z) i) ⊤ S.law := by
  have hx := S.X_cont
  apply memLp_top_of_bound (show Continuous (fun z => weight (S.X z) i)
    by unfold weight; fun_prop).aestronglyMeasurable 1
  filter_upwards [S.ae_open] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg (cube_sq hz) i)]
  exact weight_le_one _ _

theorem top_coord (i : Fin N) : MemLp (fun z => S.X z i) ⊤ S.law := by
  apply memLp_top_of_bound ((measurable_pi_apply i).comp S.measurable_X).aestronglyMeasurable 1
  filter_upwards [S.ae_open] with z hz
  exact (hz i).le

theorem integrable_WB (i j : Fin N) :
    Integrable (fun z => weight (S.X z) i * B S.A (weight (S.X z)) i j) S.law :=
  (integrable_B S i j).mul_of_top_right (top_weight S i)

theorem integrable_WXX (i j : Fin N) :
    Integrable (fun z => weight (S.X z) i * S.X z i * S.X z j) S.law := by
  have hx := S.X_cont
  exact S.integral_continuous (by unfold weight; fun_prop)

theorem integrable_correctionX (ht : S.m < 1/2) (i j : Fin N) :
    Integrable (fun z => correction S.A (S.X z) i * S.X z j) S.law := by
  simp only [correction, add_mul, mul_assoc _ (r S.A _ i)]
  exact ((integrable_rX S ht i j).mul_of_top_right (top_weight S i)).fun_add
    (((integrable_w₂l S i).mul_of_top_left (top_coord S i)).mul_of_top_left (top_coord S j))

/-- The cutoff identity after differentiating wᵢ xⱼ, including the diagonal case. -/
theorem weighted_linear (ht : S.m < 1/2) (i j : Fin N) :
    4 * (∫ z, weight (S.X z) i * S.X z i * S.X z j ∂S.law) =
      (∫ z, weight (S.X z) i * B S.A (weight (S.X z)) i j ∂S.law) +
      2 * (∫ z, correction S.A (S.X z) i * S.X z j ∂S.law) := by
  have h₁ := integrable_WB S i j
  have h₂ := (integrable_WXX S i j).const_mul 4
  have h₃ := (integrable_correctionX S ht i j).const_mul 2
  have hd : (fun z => coordDiv (field S.A (weightedTest i j)) (S.X z)) =ᵐ[S.law]
      (fun z => weight (S.X z) i * B S.A (weight (S.X z)) i j -
        4 * (weight (S.X z) i * S.X z i * S.X z j) +
        2 * (correction S.A (S.X z) i * S.X z j)) := by
    filter_upwards [ae_unit S] with z hu
    exact div_weightedTest hu (S.X_ker z) i j
  have hv := fun y (_ : IsUnit (U S.A (weight y))) => smooth_weightedTest i j y
  have hc : Integrable (fun z => cross S.A (weightedTest i j) (S.X z)) S.law := by
    simp_rw [cross_weightedTest]
    exact (integrable_rX S ht i j).mul_of_top_right (top_weight S i)
  have hz := integral_div_zero S.rows S.measurable_X S.ae_open hv (S.flux_zero hv)
    (((h₁.sub h₂).add h₃).congr hd.symm) hc
  rw [integral_congr_ae hd, integral_add (h₁.sub' h₂) h₃, integral_sub h₁ h₂,
    integral_const_mul, integral_const_mul] at hz
  linarith only [hz]

theorem bX_eq (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (i j : Fin N) :
    b A x i * x j = r A x i * x j - 3/2 * rho A i * (weight x i * x i * x j) +
      3/4 * rho A i * (correction A x i * x j) := by
  unfold b rError
  ring

theorem integrable_bX (ht : S.m < 1/2) (i j : Fin N) :
    Integrable (fun z => b S.A (S.X z) i * S.X z j) S.law := by
  simp_rw [bX_eq]
  exact ((integrable_rX S ht i j).sub' ((integrable_WXX S i j).const_mul _)).fun_add
    ((integrable_correctionX S ht i j).const_mul _)

/-- Entrywise identity for the first moment of r against the coordinates. -/
theorem det_r_matrix_entry (ht : S.m < 1/2) (i j : Fin N) :
    (∫ z, r S.A (S.X z) i * S.X z j ∂S.law) =
      3/8 * S.ρ i * (∫ z, weight (S.X z) i * B S.A (weight (S.X z)) i j ∂S.law) +
      ∫ z, b S.A (S.X z) i * S.X z j ∂S.law := by
  simp_rw [bX_eq]
  rw [integral_add ((integrable_rX S ht i j).sub' ((integrable_WXX S i j).const_mul _))
      ((integrable_correctionX S ht i j).const_mul _),
    integral_sub (integrable_rX S ht i j) ((integrable_WXX S i j).const_mul _),
    integral_const_mul, integral_const_mul]
  change _ = 3/8 * rho S.A i * _ + _
  linarith only [congrArg (fun y => rho S.A i * y) (weighted_linear S ht i j)]

/-- The entrywise expectation E[WB]. -/
def meanWB : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => ∫ z, weight (S.X z) i * B S.A (weight (S.X z)) i j ∂S.law

/-- Equation (det-r-matrix), in the ambient basis of (linear). -/
theorem det_r_matrix (ht : S.m < 1/2) :
    Matrix.of (fun i j => ∫ z, r S.A (S.X z) i * S.X z j ∂S.law) =
      (3/8 : ℝ) • (diagonal S.ρ * meanWB S) +
      Matrix.of (fun i j => ∫ z, b S.A (S.X z) i * S.X z j ∂S.law) := by
  ext i j
  simp only [meanWB, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagonal_mul, of_apply]
  rw [← mul_assoc]
  exact det_r_matrix_entry S ht i j

/-! Second moments for the new vector in (det-r-matrix). -/

private theorem sq_add_bound (u v : ℝ) :
    (u + v)^2 ≤ 2 * (u^2 + v^2) := by
  linarith only [sq_nonneg (u - v)]

theorem sum_W₂Lx_sq_le (A : Matrix (Fin k) (Fin N) ℝ) (hx : ∀ i, |x i| < 1) :
    ∑ i, (weight x i ^ 2 * l A (weight x) i * x i)^2 ≤ Mstar A (weight x) :=
  (Finset.sum_le_sum fun i _ => mul_sq_le (cube_sq hx i) _).trans (sum_w₂l_sq_le A hx)

theorem integral_W₂Lx_sq_le (ht : S.m < 1/2) :
    (∫ z, ∑ i, (weight (S.X z) i ^ 2 * l S.A (weight (S.X z)) i * S.X z i)^2
      ∂S.law) ≤ S.M := by
  let f := fun z i => weight (S.X z) i ^ 2 * l S.A (weight (S.X z)) i * S.X z i
  have hi (i : Fin N) : Integrable (fun z => f z i) S.law :=
    (integrable_w₂l S i).mul_of_top_left (top_coord S i)
  have hb : ∀ᵐ z ∂S.law, ∑ i, f z i ^ 2 ≤ Mstar S.A (weight (S.X z)) :=
    S.ae_open.mono fun _ hx => sum_W₂Lx_sq_le S.A hx
  have hs := integrable_sq_of_sum (f := f) (S.M_integrable ht)
    (fun i => (hi i).aestronglyMeasurable) hb
  exact integral_mono_ae (integrable_finsetSum _ fun i _ => hs i) (S.M_integrable ht) hb

theorem sum_correction_sq_le (hA : A * Aᵀ = 1) (hx : ∀ i, |x i| < 1) :
    ∑ i, correction A x i ^ 2 ≤ 4 * Mstar A (weight x) := by
  calc
    _ ≤ ∑ i, 2 * (r A x i ^ 2 + (weight x i ^ 2 * l A (weight x) i * x i)^2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := weighted_sq (weight_nonneg (cube_sq hx) i) (weight_le_one x i) (r A x i)
      unfold correction
      exact (sq_add_bound _ _).trans (mul_le_mul_of_nonneg_left (add_le_add
        (h.trans (mul_le_of_le_one_left (sq_nonneg _) (weight_le_one x i))) le_rfl)
        (by norm_num))
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      linarith only [sum_r_sq_le hA hx, sum_W₂Lx_sq_le A hx]

theorem sum_b_sq_le (ht : S.m < 1/2) (hx : ∀ i, |x i| < 1) :
    ∑ i, b S.A x i ^ 2 ≤
      2 * (∑ i, rError S.A x i ^ 2) + 9/2 * S.m * Mstar S.A (weight x) := by
  calc
    _ ≤ ∑ i, (2 * rError S.A x i ^ 2 + (9/8 * S.m) * correction S.A x i ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hr : rho S.A i ^ 2 ≤ S.m := rho_sq_le_m S ht i
      unfold b
      refine (sq_add_bound _ _).trans ?_
      linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg (correction S.A x i))]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (sum_correction_sq_le S.rows hx) S.m_pos.le]

theorem measurable_b (i : Fin N) : AEStronglyMeasurable (fun z => b S.A (S.X z) i) S.law := by
  have h₁ := (top_weight S i).aestronglyMeasurable.mul (measurable_r S i)
  have h₂ := (integrable_w₂l S i).aestronglyMeasurable.mul (top_coord S i).aestronglyMeasurable
  exact (measurable_rError S i).add ((h₁.add h₂).const_mul _)

theorem integrable_b_sq (ht : S.m < 1/2) (i : Fin N) :
    Integrable (fun z => b S.A (S.X z) i ^ 2) S.law := by
  have hr := integrable_finsetSum Finset.univ (fun j _ => integrable_rError_sq S ht j)
  exact integrable_sq_of_sum (f := fun z => b S.A (S.X z))
    ((hr.const_mul 2).fun_add ((S.M_integrable ht).const_mul (9/2 * S.m)))
    (measurable_b S) (S.ae_open.mono fun _ hx => sum_b_sq_le S ht hx) i

def bConstant (m₀ : ℝ) := 2 * rConstant m₀ + 9/2 * (alpha m₀)^2

/-- The second moment estimate in (det-r-matrix). -/
theorem det_r_matrix_b {m₀ : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    (∫ z, ∑ i, b S.A (S.X z) i ^ 2 ∂S.law) ≤ bConstant m₀ * S.m * S.δ := by
  have ht := hm.trans_lt h₀
  have hr := integrable_finsetSum Finset.univ (fun j _ => integrable_rError_sq S ht j)
  have hM := S.M_integrable ht
  refine (integral_mono_ae (integrable_finsetSum _ (fun i _ => integrable_b_sq S ht i))
    ((hr.const_mul 2).fun_add (hM.const_mul (9/2 * S.m)))
    (S.ae_open.mono fun _ hx => sum_b_sq_le S ht hx)).trans ?_
  rw [integral_add (hr.const_mul _) (hM.const_mul _), integral_const_mul, integral_const_mul]
  have hr' : (∫ z, ∑ i, rError S.A (S.X z) i ^ 2 ∂S.law) ≤ rConstant m₀ * S.m * S.δ :=
    det_r S hm h₀
  change _ + 9/2 * S.m * S.M ≤ _
  unfold bConstant
  linarith only [hr', mul_le_mul_of_nonneg_left (M_uniform S hm h₀) S.m_pos.le]

theorem sum_integral_b_sq {m₀ : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    (∑ i, ∫ z, b S.A (S.X z) i ^ 2 ∂S.law) ≤ bConstant m₀ * S.m * S.δ := by
  rw [← integral_finsetSum _ (fun i _ => integrable_b_sq S (hm.trans_lt h₀) i)]
  exact det_r_matrix_b S hm h₀

/-! Control of the weighted expectation of WB. -/

/-- The inverse term W² P W subtracted from W² in WB. -/
def WWPW (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :=
  W (weight x) * WPW A x

theorem WWPW_apply (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) (i j : Fin N) :
    WWPW A x i j = weight x i * WPW A x i j := by
  rw [WWPW, W, diagonal_mul]

theorem WPW_row_sq (hu : IsUnit (U A (weight x))) (hx : ∀ i, |x i| < 1) (i : Fin N) :
    ∑ j, WPW A x i j ^ 2 ≤ weight x i ^ 2 * l A (weight x) i := by
  have he : l A (weight x) i =
      ∑ j, (P A (weight x) i j * weight x j) * P A (weight x) j i := by
    have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M i i) (PWP hu)
    change (P A (weight x) * W (weight x) * P A (weight x)) i i = _ at h
    rw [Matrix.mul_apply] at h
    simpa only [W, mul_diagonal, l, diag_apply] using h.symm
  rw [he, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hs : P A (weight x) j i = P A (weight x) i j :=
    congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M i j) (P_symm A (weight x))
  rw [WPW, W, mul_diagonal, diagonal_mul, hs, mul_comm _ (weight x j)]
  refine (weighted_sq (weight_nonneg (cube_sq hx) j) (weight_le_one x j) _).trans_eq ?_
  ring

theorem WWPW_row_sq (hu : IsUnit (U A (weight x))) (hx : ∀ i, |x i| < 1) (i : Fin N) :
    ∑ j, WWPW A x i j ^ 2 ≤ weight x i ^ 2 * l A (weight x) i := by
  refine le_trans ?_ (WPW_row_sq hu hx i)
  refine Finset.sum_le_sum fun j _ => ?_
  rw [WWPW_apply]
  exact (weighted_sq (weight_nonneg (cube_sq hx) i) (weight_le_one x i) _).trans
    (mul_le_of_le_one_left (sq_nonneg _) (weight_le_one x i))

theorem integrable_WWPW (i j : Fin N) :
    Integrable (fun z => WWPW S.A (S.X z) i j) S.law := by
  simp_rw [WWPW_apply]
  exact (integrable_WPW S i j).mul_of_top_right (top_weight S i)

theorem ae_WWPW_row_sq (i : Fin N) :
    ∀ᵐ z ∂S.law, ∑ j, WWPW S.A (S.X z) i j ^ 2 ≤
      weight (S.X z) i ^ 2 * l S.A (weight (S.X z)) i := by
  filter_upwards [ae_unit S, S.ae_open] with z hu hx
  exact WWPW_row_sq hu hx i

theorem integral_WWPW_row_sq (i : Fin N) :
    ∑ j, (∫ z, WWPW S.A (S.X z) i j ∂S.law)^2 ≤
      ∫ z, weight (S.X z) i ^ 2 * l S.A (weight (S.X z)) i ∂S.law :=
  sum_sq_integral_le (f := fun z => WWPW S.A (S.X z) i)
    (integrable_w₂l S i) (integrable_WWPW S i) (ae_WWPW_row_sq S i)

/-- The Cauchy–Schwarz estimate for the diagonal of WPW. -/
theorem weighted_diag_le (ht : S.m < 1/2) :
    ∑ i, S.ρ i ^ 2 * (∫ z, weight (S.X z) i ^ 2 * l S.A (weight (S.X z)) i ∂S.law) ≤
      S.m * Real.sqrt S.δ * Real.sqrt S.M := by
  let d := fun i => ∫ z, weight (S.X z) i ^ 2 * l S.A (weight (S.X z)) i ∂S.law
  have hd (i) : 0 ≤ d i :=
    (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (integral_WWPW_row_sq S i)
  rw [mul_assoc]
  refine le_trans (b := S.m * ∑ i, S.ρ i * d i) ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc, sq (S.ρ i)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (S.ρ_le_m i) (S.ρ_nonneg i)) (hd i)
  · exact mul_le_mul_of_nonneg_left ((Real.sum_mul_le_sqrt_mul_sqrt Finset.univ S.ρ d).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sum_integral_w₂l_sq_le S ht))
        (Real.sqrt_nonneg _))) S.m_pos.le

theorem weighted_diag_uniform {m₀ : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    ∑ i, S.ρ i ^ 2 * (∫ z, weight (S.X z) i ^ 2 * l S.A (weight (S.X z)) i ∂S.law) ≤
      alpha m₀ * S.m * S.δ := by
  have ht := hm.trans_lt h₀
  have ha : Real.sqrt S.M ≤ alpha m₀ * Real.sqrt S.δ :=
    (S.inverse_weight ht).1.trans (mul_le_mul_of_nonneg_right
      (S.a_le_of_m_le hm h₀) (Real.sqrt_nonneg _))
  refine (weighted_diag_le S ht).trans ((mul_le_mul_of_nonneg_left ha
    (mul_nonneg S.m_pos.le (Real.sqrt_nonneg _))).trans_eq ?_)
  rw [show S.m * Real.sqrt S.δ * (alpha m₀ * Real.sqrt S.δ) =
      alpha m₀ * S.m * (Real.sqrt S.δ)^2 by ring, Real.sq_sqrt S.δ_pos.le]

open scoped Matrix.Norms.Frobenius

theorem frobenius_weighted (M : Matrix (Fin N) (Fin N) ℝ) :
    ‖diagonal S.ρ * M‖^2 = ∑ i, S.ρ i ^ 2 * ∑ j, M i j ^ 2 := by
  rw [Weighted.frobenius_sq_sum, Finset.sum_comm]
  simp only [diagonal_mul, mul_pow, Finset.mul_sum]

theorem integrable_WWPW_row_sq (i : Fin N) :
    Integrable (fun z => ∑ j, WWPW S.A (S.X z) i j ^ 2) S.law :=
  integrable_finsetSum _ fun j _ => integrable_sq_of_sum (f := fun z => WWPW S.A (S.X z) i)
    (integrable_w₂l S i) (fun a => (integrable_WWPW S i a).aestronglyMeasurable)
    (ae_WWPW_row_sq S i) j

theorem integrable_weighted_WWPW_sq :
    Integrable (fun z => ‖diagonal S.ρ * WWPW S.A (S.X z)‖^2) S.law := by
  simp_rw [frobenius_weighted]
  exact integrable_finsetSum _ fun i _ => (integrable_WWPW_row_sq S i).const_mul _

/-- The row estimate gives the diagonal bound with no smallness assumption on m. -/
theorem integral_weighted_WWPW_sq_le_diag :
    (∫ z, ‖diagonal S.ρ * WWPW S.A (S.X z)‖^2 ∂S.law) ≤
      ∑ i, S.ρ i ^ 2 * (∫ z, weight (S.X z) i ^ 2 * l S.A (weight (S.X z)) i ∂S.law) := by
  simp_rw [frobenius_weighted]
  rw [integral_finsetSum _ (fun i _ => (integrable_WWPW_row_sq S i).const_mul _)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae (integrable_WWPW_row_sq S i)
    (integrable_w₂l S i) (ae_WWPW_row_sq S i)) (sq_nonneg _)

/-- The final estimate for the inverse term in §8, before replacing M by its bound. -/
theorem integral_weighted_WWPW_sq (ht : S.m < 1/2) :
    (∫ z, ‖diagonal S.ρ * WWPW S.A (S.X z)‖^2 ∂S.law) ≤
      S.m * Real.sqrt (S.δ * S.M) := by
  rw [Real.sqrt_mul S.δ_pos.le, ← mul_assoc]
  exact (integral_weighted_WWPW_sq_le_diag S).trans (weighted_diag_le S ht)

def meanWWPW : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => ∫ z, WWPW S.A (S.X z) i j ∂S.law

theorem weighted_meanWWPW_sq {m₀ : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    ‖diagonal S.ρ * meanWWPW S‖^2 ≤ alpha m₀ * S.m * S.δ := by
  rw [frobenius_weighted]
  refine le_trans ?_ (weighted_diag_uniform S hm h₀)
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (integral_WWPW_row_sq S i)
    (sq_nonneg _)

def meanW₂ (i : Fin N) := ∫ z, weight (S.X z) i ^ 2 ∂S.law

theorem marginal_W₂ (i : Fin N) : |meanW₂ S i - 8/15| ≤ 2 * S.Dcoord i := by
  have hb (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) : |Inertia.w t ^ 2| ≤ 1 := by
    have hw := Inertia.w_nonneg (abs_le.mpr ht)
    rw [abs_of_nonneg (sq_nonneg _), sq]
    exact (mul_le_of_le_one_right hw (Inertia.w_le_one t)).trans (Inertia.w_le_one t)
  have h := S.marginal_error (f := fun t => Inertia.w t ^ 2) (by unfold Inertia.w; fun_prop) hb i
  have he : CubeSections.mean (fun t => Inertia.w t ^ 2) = 8/15 := Inertia.mean_w_sq
  rw [he, mul_one] at h
  exact h

theorem meanWB_eq : meanWB S = diagonal (meanW₂ S) - meanWWPW S := by
  ext i j
  have he (z) : weight (S.X z) i * B S.A (weight (S.X z)) i j =
      weight (S.X z) i * W (weight (S.X z)) i j - WWPW S.A (S.X z) i j := by
    rw [B, Matrix.sub_apply, mul_sub, WWPW_apply]
  have hi := (integrable_W S i j).mul_of_top_right (top_weight S i)
  simp only [meanWB, meanWWPW, of_apply, Matrix.sub_apply, he]
  rw [integral_sub (show Integrable
    (fun z => weight (S.X z) i * W (weight (S.X z)) i j) S.law from hi) (integrable_WWPW S i j)]
  by_cases hij : i = j
  · subst j
    simp [W, meanW₂, sq]
  · simp [W, hij]

theorem weighted_meanW₂_sq {m₀ : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    ‖diagonal S.ρ * (diagonal (meanW₂ S) - (8/15 : ℝ) • 1)‖^2 ≤
      4 * qConstant m₀ * S.m * S.δ := by
  have he : diagonal S.ρ * (diagonal (meanW₂ S) - (8/15 : ℝ) • 1) =
      diagonal (fun i => S.ρ i * (meanW₂ S i - 8/15)) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [diagonal_mul]
    · simp [diagonal_mul, hij]
  rw [he, Weighted.frobenius_diagonal_sq, Weighted.delta]
  calc
    _ ≤ 4 * ∑ i, S.ρ i ^ 2 * S.Dcoord i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_pow, ← sq_abs (meanW₂ S i - 8/15)]
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (marginal_W₂ S i) 2) (sq_nonneg _)).trans_eq (by ring)
    _ ≤ _ := by linarith only [sum_rho_sq_D_sq S hm h₀]

def wbConstant (m₀ : ℝ) := 2 * (4 * qConstant m₀ + alpha m₀)

/-- The weighted Hilbert–Schmidt approximation following (det-r-matrix). -/
theorem det_r_matrix_WB {m₀ : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    ‖diagonal S.ρ * (meanWB S - (8/15 : ℝ) • 1)‖^2 ≤ wbConstant m₀ * S.m * S.δ := by
  rw [meanWB_eq, sub_right_comm, Matrix.mul_sub]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    ((sq_add_bound _ _).trans ?_)
  unfold wbConstant
  linarith only [weighted_meanW₂_sq S hm h₀, weighted_meanWWPW_sq S hm h₀]

/-! Equivalent matrix and Euclidean notation for the coordinate formulas. -/

theorem rError_eq (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :
    rError A x = r A x - (3/2 : ℝ) • ((diagonal (rho A) * W (weight x)) *ᵥ x) := by
  funext i
  simp only [rError, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← mulVec_mulVec, W,
    mulVec_diagonal]
  ring

theorem correction_eq (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :
    correction A x = W (weight x) *ᵥ r A x +
      (W (weight x) ^ 2 * L A (weight x)) *ᵥ x := by
  funext i
  simp only [correction, Pi.add_apply, sq, ← mulVec_mulVec, W, L, mulVec_diagonal]
  ring

theorem b_eq (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :
    b A x = r A x - (3/2 : ℝ) • ((diagonal (rho A) * W (weight x)) *ᵥ x) +
      (3/4 : ℝ) • (diagonal (rho A) *ᵥ (W (weight x) *ᵥ r A x +
        (W (weight x) ^ 2 * L A (weight x)) *ᵥ x)) := by
  rw [← rError_eq, ← correction_eq]
  funext i
  simp only [b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal, mul_assoc]

theorem WWPW_eq (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :
    WWPW A x = W (weight x) ^ 2 * P A (weight x) * W (weight x) := by
  simp only [WWPW, WPW, sq, Matrix.mul_assoc]

theorem meanWB_apply (i j : Fin N) :
    meanWB S i j = ∫ z, (W (weight (S.X z)) * B S.A (weight (S.X z))) i j ∂S.law := by
  simp only [meanWB, Matrix.of_apply, W, diagonal_mul]

theorem det_r_norm {m₀ : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    (∫ z, ‖WithLp.toLp 2 (r S.A (S.X z) - (3/2 : ℝ) •
      ((diagonal S.ρ * W (weight (S.X z))) *ᵥ S.X z))‖^2 ∂S.law) ≤
      rConstant m₀ * S.m * S.δ := by
  change (∫ z, ‖WithLp.toLp 2 (r S.A (S.X z) - (3/2 : ℝ) •
    ((diagonal (rho S.A) * W (weight (S.X z))) *ᵥ S.X z))‖^2 ∂S.law) ≤ _
  simp only [← rError_eq, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  exact det_r S hm h₀

theorem det_r_matrix_b_norm {m₀ : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    (∫ z, ‖WithLp.toLp 2 (b S.A (S.X z))‖^2 ∂S.law) ≤ bConstant m₀ * S.m * S.δ := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  exact det_r_matrix_b S hm h₀

theorem alpha_pos {m₀ : ℝ} (h₀ : m₀ < 1/2) : 0 < alpha m₀ := by
  have h : Real.sqrt (2*m₀) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith only [h₀])
  exact div_pos (by norm_num) (sub_pos.mpr h)

theorem rConstant_pos (m₀ : ℝ) : 0 < rConstant m₀ := by
  have := ReferenceField.energyConstant_pos m₀
  unfold rConstant discConstant
  positivity

theorem diagConstant_pos (m₀ : ℝ) : 0 < diagConstant m₀ := by
  have := rConstant_pos m₀
  unfold diagConstant discConstant qConstant
  positivity

theorem bConstant_pos (m₀ : ℝ) : 0 < bConstant m₀ := by
  have := rConstant_pos m₀
  unfold bConstant
  positivity

theorem wbConstant_pos {m₀ : ℝ} (h₀ : m₀ < 1/2) : 0 < wbConstant m₀ := by
  have := alpha_pos h₀
  unfold wbConstant qConstant
  positivity

end CubeSections.RemainderR

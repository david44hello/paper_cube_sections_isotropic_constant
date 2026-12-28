-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
public import CubeSections.TangentIntegral
public import CubeSections.Deficit
public import CubeSections.Inverse

@[expose] public section
noncomputable section
namespace CubeSections.InverseWeight

open Matrix MeasureTheory Real Tangent Cutoff
open scoped Matrix ContDiff

variable {N k : ℕ}

/-- The integrand of 𝒥, in the matrix order used for the weighted estimates. -/
def traceError (A : Matrix (Fin k) (Fin N) ℝ) (w : Fin N → ℝ) : ℝ :=
  (U A w * (T A w - (3/2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)) ^ 2).trace

/-- Squared discrepancy measured with the individual weights. -/
def discrepancy (A : Matrix (Fin k) (Fin N) ℝ) (w : Fin N → ℝ) : ℝ :=
  ∑ i, w i * (l A w i - 3/2 * rho A i) ^ 2

theorem traceError_eq {A : Matrix (Fin k) (Fin N) ℝ} {w : Fin N → ℝ}
    (hu : IsUnit (U A w)) :
    traceError A w = (T A w).trace - 2 * (3/2) * k + (3/2)^2 * (U A w).trace := by
  rw [traceError, sq, trace_mul_cycle', ← centered_trace hu, transpose_sub,
    transpose_smul, transpose_one, T_symm, Matrix.mul_assoc]

theorem discrepancy_nonneg (A : Matrix (Fin k) (Fin N) ℝ) {w : Fin N → ℝ}
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ discrepancy A w :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

theorem discrepancy_le {A : Matrix (Fin k) (Fin N) ℝ} {w : Fin N → ℝ} {m : ℝ}
    (hu : IsUnit (U A w)) (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, rho A i ≤ m) :
    discrepancy A w ≤ m * traceError A w := by
  rw [traceError_eq hu]
  exact centered_l_sq_le hu hw hm (3/2)

open scoped Matrix.Norms.Operator in
theorem continuousAt_discrepancy {A : Matrix (Fin k) (Fin N) ℝ} {x : Fin N → ℝ}
    (hu : IsUnit (U A (weight x))) :
    ContinuousAt (fun y => discrepancy A (weight y)) x := by
  have hc : ContDiffAt ℝ ∞ (fun y => discrepancy A (weight y)) x := by
    unfold discrepancy
    refine ContDiffAt.sum fun i _ => ?_
    exact (contDiffAt_pi.mp (smooth_weight x) i).mul
      (((smooth_entry (smooth_P hu) i i).sub contDiffAt_const).pow 2)
  exact hc.continuousAt

/-- Scalar form of Minkowski after integrating the family of Young inequalities.
The discriminant argument also allows zero on either side. -/
theorem sqrt_le_add_of_young {F G C : ℝ} (hg : 0 ≤ G) (hc : 0 ≤ C)
    (hy : ∀ r : ℝ, 0 ≤ r → r * F ≤ (1+r) * G + (r*r+r) * C) :
    √F ≤ √C + √G := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  by_cases he : F ≤ C + G
  · linarith only [he, Real.sq_sqrt hg, Real.sq_sqrt hc,
      mul_nonneg (Real.sqrt_nonneg C) (Real.sqrt_nonneg G)]
  have h : ∀ r : ℝ, 0 ≤ C * (r*r) + (G+C-F)*r + G := by
    intro r
    rcases le_total 0 r with hr|hr
    · linarith only [hy r hr]
    · exact add_nonneg (add_nonneg (mul_nonneg hc (mul_self_nonneg _))
        (mul_nonneg_of_nonpos_of_nonpos (by linarith only [he]) hr)) hg
  have hd := discrim_le_zero h
  unfold discrim at hd
  have hx : F-C-G ≤ 2 * √C * √G := by
    have hp : F-C-G ≤ √(2^2 * C * G) :=
      Real.le_sqrt_of_sq_le (by linarith only [hd])
    rwa [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)] at hp
  linarith only [hx, Real.sq_sqrt hg, Real.sq_sqrt hc]

/-- Minkowski with a random weight between zero and one, and a fixed reference
vector. Only the two random squared lengths need to be integrable. -/
theorem weighted_minkowski {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w u : Ω → ι → ℝ} (v : ι → ℝ)
    (hw : ∀ᵐ z ∂μ, ∀ i, 0 ≤ w z i) (hw1 : ∀ᵐ z ∂μ, ∀ i, w z i ≤ 1)
    (hu : Integrable (fun z => ∑ i, w z i * u z i ^ 2) μ)
    (hd : Integrable (fun z => ∑ i, w z i * (u z i - v i)^2) μ) :
    √(∫ z, ∑ i, w z i * u z i ^ 2 ∂μ) ≤
      √(∑ i, v i ^ 2) + √(∫ z, ∑ i, w z i * (u z i - v i)^2 ∂μ) := by
  refine sqrt_le_add_of_young ?_ (Finset.sum_nonneg fun i _ => sq_nonneg _) ?_
  · apply integral_nonneg_of_ae
    filter_upwards [hw] with z hz
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hz i) (sq_nonneg _)
  intro r hr
  have h := integral_mono_ae (hu.const_mul r)
    ((hd.const_mul (1+r)).add (integrable_const ((r*r+r) * ∑ i, v i ^ 2))) (by
      filter_upwards [hw, hw1] with z hz hz1
      simp only [Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hs := mul_nonneg (hz i) (sq_nonneg (u z i - v i - r*v i))
      have hb := mul_nonneg (show 0 ≤ r*r+r by positivity)
        (mul_nonneg (sub_nonneg.mpr (hz1 i)) (sq_nonneg (v i)))
      linarith only [hs, hb])
  simp only [Pi.add_apply] at h
  rwa [integral_add (hd.const_mul _) (integrable_const _), integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul] at h

end CubeSections.InverseWeight

namespace CubeSections.Section
open InverseWeight Tangent Cutoff Matrix MeasureTheory Real
variable {N k : ℕ} (S : Section N k)

def J : ℝ := ∫ z, traceError S.A (Tangent.weight (S.X z)) ∂S.law

theorem M_nonneg : 0 ≤ S.M := by
  apply integral_nonneg_of_ae
  filter_upwards [S.ae_open] with z hz
  exact Mstar_nonneg _ (weight_nonneg (cube_sq hz))

theorem trace_U_integrable :
    Integrable (fun z => (U S.A (Tangent.weight (S.X z))).trace) S.law := by
  simp_rw [U_trace]
  have hx := S.X_cont
  exact S.integral_continuous (by unfold Tangent.weight; fun_prop)

theorem traceError_ae :
    (fun z => traceError S.A (Tangent.weight (S.X z))) =ᵐ[S.law]
      (fun z => (T S.A (Tangent.weight (S.X z))).trace - 2 * (3/2) * k +
        (3/2)^2 * (U S.A (Tangent.weight (S.X z))).trace) := by
  filter_upwards [S.ae_open] with z hz
  exact traceError_eq (open_cube_posDef S.rows hz).isUnit

theorem J_integrable (hm : S.m < 1/2) :
    Integrable (fun z => traceError S.A (Tangent.weight (S.X z))) S.law :=
  (((S.trace_integrable hm).sub (integrable_const _)).add
    (S.trace_U_integrable.const_mul _)).congr S.traceError_ae.symm

/-- The diagonal deficits give exactly the correction to the inverse trace. -/
theorem J_eq (hm : S.m < 1/2) :
    S.J = S.invTrace - 3/2*k + 3/4 * ∑ i, S.ρ i * S.Dcoord i := by
  have hi : Integrable (fun z => (T S.A (Tangent.weight (S.X z))).trace -
      2 * (3/2) * k) S.law := (S.trace_integrable hm).sub (integrable_const _)
  rw [Section.J, integral_congr_ae S.traceError_ae,
    integral_add hi (S.trace_U_integrable.const_mul _),
    integral_sub (S.trace_integrable hm) (integrable_const _),
    integral_const, integral_const_mul, S.trace_U, invTrace]
  simp only [probReal_univ, one_smul]
  ring

theorem J_le_trace_deficit (hm : S.m < 1/2) :
    S.J ≤ 2*S.M + 3/4 * ∑ i, S.ρ i * S.Dcoord i := by
  rw [S.J_eq hm]
  linarith only [(S.inverse_trace hm).1]

theorem discrepancy_ae_le :
    ∀ᵐ z ∂S.law, discrepancy S.A (Tangent.weight (S.X z)) ≤
      S.m * traceError S.A (Tangent.weight (S.X z)) := by
  filter_upwards [S.ae_open] with z hz
  exact InverseWeight.discrepancy_le (open_cube_posDef S.rows hz).isUnit
    (weight_nonneg (cube_sq hz)) S.ρ_le_m

theorem J_nonneg : 0 ≤ S.J := by
  apply integral_nonneg_of_ae
  filter_upwards [S.ae_open, S.discrepancy_ae_le] with z hz h
  exact nonneg_of_mul_nonneg_right
    ((discrepancy_nonneg _ (weight_nonneg (cube_sq hz))).trans h) S.m_pos

theorem discrepancy_integrable (hm : S.m < 1/2) :
    Integrable (fun z => discrepancy S.A (Tangent.weight (S.X z))) S.law := by
  refine ((S.J_integrable hm).const_mul S.m).mono'
    (ae_meas S.measurable_X
      (S.ae_open.mono fun _ hz => (open_cube_posDef S.rows hz).isUnit)
      (fun _ hu => continuousAt_discrepancy hu)) ?_
  filter_upwards [S.ae_open, S.discrepancy_ae_le] with z hz h
  rw [Real.norm_eq_abs, abs_of_nonneg (discrepancy_nonneg _ (weight_nonneg (cube_sq hz)))]
  exact h

theorem discrepancy_le_mJ (hm : S.m < 1/2) :
    (∫ z, discrepancy S.A (Tangent.weight (S.X z)) ∂S.law) ≤ S.m * S.J := by
  unfold Section.J
  rw [← integral_const_mul]
  exact integral_mono_ae (S.discrepancy_integrable hm) ((S.J_integrable hm).const_mul _)
    S.discrepancy_ae_le

theorem sqrt_Dcoord_sq_le
    (hQ : ∑ i, S.Dcoord i ^ 2 ≤ (1 + 2 / √3)^2 * S.M) :
    √(∑ i, S.Dcoord i ^ 2) ≤ (1 + 2 / √3) * √S.M := by
  refine (Real.sqrt_le_sqrt hQ).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

theorem J_le_before_absorb (hm : S.m < 1/2)
    (hQ : ∑ i, S.Dcoord i ^ 2 ≤ (1 + 2 / √3)^2 * S.M) :
    S.J ≤ 2 * (√S.M + √S.δ / 2)^2 := by
  have hc : ∑ i, S.ρ i * S.Dcoord i ≤ √S.δ * ((1 + 2 / √3) * √S.M) :=
    (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ S.ρ S.Dcoord).trans
      (mul_le_mul_of_nonneg_left (S.sqrt_Dcoord_sq_le hQ) (Real.sqrt_nonneg _))
  have hcoef : 3/4 * (1 + 2 / √3) ≤ 2 := by
    have h : 2 / √3 ≤ 5/3 := by
      apply (div_le_iff₀ (by positivity)).mpr
      have hr : (6/5 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
      linarith
    linarith
  linarith only [S.J_le_trace_deficit hm, hc, Real.sq_sqrt S.M_nonneg, sq_nonneg (√S.δ),
    mul_le_mul_of_nonneg_right hcoef (show 0 ≤ √S.δ * √S.M by positivity)]

/-- First take the weighted RMS triangle inequality with reference 3ρ/2. -/
theorem sqrt_M_le_discrepancy (hm : S.m < 1/2) :
    √S.M ≤ 1.5 * √S.δ +
      √(∫ z, discrepancy S.A (Tangent.weight (S.X z)) ∂S.law) := by
  have hv : √(∑ i, ((3/2 : ℝ) * S.ρ i)^2) = 1.5 * √S.δ := by
    simp_rw [mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num), δ]
    norm_num
  rw [← hv]
  exact weighted_minkowski (w := fun z => Tangent.weight (S.X z))
    (u := fun z => l S.A (Tangent.weight (S.X z))) (fun i => 3/2 * S.ρ i)
    (S.ae_open.mono fun _ hz => weight_nonneg (cube_sq hz))
    (Filter.Eventually.of_forall fun _ => weight_le_one _)
    (S.M_integrable hm) (S.discrepancy_integrable hm)

theorem sqrt_M_le_before_absorb (hm : S.m < 1/2) :
    √S.M ≤ 1.5 * √S.δ + √(S.m * S.J) :=
  (S.sqrt_M_le_discrepancy hm).trans
    (add_le_add le_rfl (Real.sqrt_le_sqrt (S.discrepancy_le_mJ hm)))

/-- The first bound in (invweight). -/
theorem sqrt_M_le (hm : S.m < 1/2)
    (hQ : ∑ i, S.Dcoord i ^ 2 ≤ (1 + 2 / √3)^2 * S.M) :
    √S.M ≤ S.a * √S.δ :=
  (Inverse.absorb S.m_pos.le hm S.δ_pos.le
    (S.J_le_before_absorb hm hQ) (S.sqrt_M_le_before_absorb hm)).1

theorem M_le (hm : S.m < 1/2)
    (hQ : ∑ i, S.Dcoord i ^ 2 ≤ (1 + 2 / √3)^2 * S.M) :
    S.M ≤ S.a^2 * S.δ := by
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (S.sqrt_M_le hm hQ) 2
  rwa [Real.sq_sqrt S.M_nonneg, mul_pow, Real.sq_sqrt S.δ_pos.le] at h

/-- The second bound in (invweight). -/
theorem J_le (hm : S.m < 1/2)
    (hQ : ∑ i, S.Dcoord i ^ 2 ≤ (1 + 2 / √3)^2 * S.M) :
    S.J ≤ 2 * (S.a + 1/2)^2 * S.δ :=
  (Inverse.absorb S.m_pos.le hm S.δ_pos.le
    (S.J_le_before_absorb hm hQ) (S.sqrt_M_le_before_absorb hm)).2

/-- The first bound in (smallmixed), with an explicit constant. -/
theorem discrepancy_le (hm : S.m < 1/2)
    (hQ : ∑ i, S.Dcoord i ^ 2 ≤ (1 + 2 / √3)^2 * S.M) :
    (∫ z, discrepancy S.A (Tangent.weight (S.X z)) ∂S.law) ≤
      2 * (S.a + 1/2)^2 * S.m * S.δ := by
  exact (S.discrepancy_le_mJ hm).trans
    ((mul_le_mul_of_nonneg_left (S.J_le hm hQ) S.m_pos.le).trans_eq (by ring))

theorem a_nonneg (hm : S.m < 1/2) : 0 ≤ S.a := by
  have hr : √(2*S.m) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  exact div_nonneg (by norm_num) (sub_nonneg.mpr hr.le)

theorem rms_discrepancy_le (hm : S.m < 1/2)
    (hQ : ∑ i, S.Dcoord i ^ 2 ≤ (1 + 2 / √3)^2 * S.M) :
    √(∫ z, discrepancy S.A (Tangent.weight (S.X z)) ∂S.law) ≤
      (S.a + 1/2) * √(2 * S.m * S.δ) := by
  have ha := S.a_nonneg hm
  refine (Real.sqrt_le_sqrt (S.discrepancy_le hm hQ)).trans_eq ?_
  rw [show 2 * (S.a + 1/2)^2 * S.m * S.δ = (S.a + 1/2)^2 * (2 * S.m * S.δ) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- (exceptionalD) given the mixed-term estimate from the energy lemma. -/
theorem exceptional_inertia (hm : S.m < 1/2)
    (hQ : ∑ i, S.Dcoord i ^ 2 ≤ (1 + 2 / √3)^2 * S.M)
    (hz : |S.mixed| ≤ √(3.6*k) * √S.M) :
    |S.D - 0.4*k| ≤ 0.9*S.a^2*S.δ + 3.8*S.a*√((k:ℝ)*S.δ) := by
  exact Inverse.exceptional_inertia S.M_nonneg S.k_pos.le S.δ_pos.le (S.a_nonneg hm)
    (S.sqrt_M_le hm hQ) hz (S.inertia_bound hm)

open scoped Matrix.Norms.Frobenius in
/-- Hilbert–Schmidt form of the third estimate in (invweight). -/
theorem Dcoord_frobenius_le
    (hQ : ∑ i, S.Dcoord i ^ 2 ≤ (1 + 2 / √3)^2 * S.M) :
    ‖diagonal S.Dcoord‖ ≤ (1 + 2 / √3) * √S.M := by
  have he : ‖diagonal S.Dcoord‖ ^ 2 = ∑ i, S.Dcoord i ^ 2 := by
    have h : ‖diagonal S.Dcoord‖ ^ 2 =
        (diagonal S.Dcoord * (diagonal S.Dcoord)ᵀ).trace := by
      simpa using Matrix.frobenius_norm_sq_eq_trace (diagonal S.Dcoord)
    rw [h, diagonal_transpose, diagonal_mul_diagonal]
    simp [Matrix.trace, sq]
  simpa only [← he, Real.sqrt_sq (norm_nonneg _)] using S.sqrt_Dcoord_sq_le hQ

open scoped Matrix.Norms.Frobenius in
/-- Normalization by √δ for the uniform replacement estimate. -/
theorem Dcoord_frobenius_le_delta (hm : S.m < 1/2)
    (hQ : ∑ i, S.Dcoord i ^ 2 ≤ (1 + 2 / √3)^2 * S.M) :
    ‖diagonal S.Dcoord‖ ≤ ((1 + 2 / √3) * S.a) * √S.δ := by
  rw [mul_assoc]
  exact (S.Dcoord_frobenius_le hQ).trans
    (mul_le_mul_of_nonneg_left (S.sqrt_M_le hm hQ) (by positivity))

/-! Uniform constants for the subsequent replacement and small-mixed-term estimates. -/

theorem a_le_of_m_le {m₀ : ℝ} (hm : S.m ≤ m₀) (hm₀ : m₀ < 1/2) :
    S.a ≤ 2 / (1 - √(2*m₀)) := by
  have h : √(2*m₀) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  exact div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr h)
    (sub_le_sub_left (Real.sqrt_le_sqrt (by linarith only [hm])) _)

theorem M_le_uniform {m₀ : ℝ} (hm : S.m ≤ m₀) (hm₀ : m₀ < 1/2)
    (hQ : ∑ i, S.Dcoord i ^ 2 ≤ (1 + 2 / √3)^2 * S.M) :
    S.M ≤ (2 / (1 - √(2*m₀)))^2 * S.δ := by
  have ht := hm.trans_lt hm₀
  exact (S.M_le ht hQ).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (S.a_nonneg ht) (S.a_le_of_m_le hm hm₀) 2) S.δ_pos.le)

theorem J_le_uniform {m₀ : ℝ} (hm : S.m ≤ m₀) (hm₀ : m₀ < 1/2)
    (hQ : ∑ i, S.Dcoord i ^ 2 ≤ (1 + 2 / √3)^2 * S.M) :
    S.J ≤ 2 * (2 / (1 - √(2*m₀)) + 1/2)^2 * S.δ := by
  have ht := hm.trans_lt hm₀
  have ha := S.a_nonneg ht
  exact (S.J_le ht hQ).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add (S.a_le_of_m_le hm hm₀) le_rfl) 2)
    (by norm_num)) S.δ_pos.le)

open scoped Matrix.Norms.Frobenius in
theorem Dcoord_frobenius_le_uniform {m₀ : ℝ} (hm : S.m ≤ m₀) (hm₀ : m₀ < 1/2)
    (hQ : ∑ i, S.Dcoord i ^ 2 ≤ (1 + 2 / √3)^2 * S.M) :
    ‖diagonal S.Dcoord‖ ≤ ((1 + 2 / √3) * (2 / (1 - √(2*m₀)))) * √S.δ :=
  (S.Dcoord_frobenius_le_delta (hm.trans_lt hm₀) hQ).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (S.a_le_of_m_le hm hm₀)
      (by positivity)) (Real.sqrt_nonneg _))

end CubeSections.Section

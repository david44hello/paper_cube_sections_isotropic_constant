-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
public import CubeSections.Endpoint
public import CubeSections.HeatPeak

@[expose] public section
noncomputable section
namespace CubeSections.HeatSums

open MeasureTheory Set Filter Endpoint
open scoped RealInnerProductSpace Topology Matrix

variable {N k : ℕ}

/-! Coordinate integration by parts for the Gaussian weight on the full cube.
The face integral uses the whole cube as its domain, with one coordinate replaced.
This keeps the same normalization as `Endpoint.profile`. Applying the resulting
boundary formula to the negative first derivative and to the coordinate times
the weight gives the two sums in the paper's heat identity. -/

def face (i : Fin N) (F : Vec N → ℝ) (t : ℝ) : ℝ :=
  ∫ x in box N, F (put i x t)

lemma face_cont (i : Fin N) {F : Vec N → ℝ} (hF : Continuous F) :
    Continuous (face i F) :=
  continuous_parametric_integral_of_continuous
    (f := fun t x => F (put i x t)) (hF.comp (put_cont i)) (box_compact N)

/-- Differentiating the integral on a moving coordinate face. -/
lemma face_deriv (i : Fin N) {F D : Vec N → ℝ} (hF : Continuous F) (hD : Continuous D)
    (hd : ∀ x t, HasDerivAt (fun u => F (put i x u)) (D (put i x t)) t) (t : ℝ) :
    HasDerivAt (face i F) (face i D t) t := by
  have hc (G : Vec N → ℝ) (hg : Continuous G) (u : ℝ) :
      Continuous (fun x => G (put i x u)) :=
    hg.comp ((put_cont i).comp (by fun_prop : Continuous (fun x : Vec N => (u, x))))
  have hI : Icc (t - 1) (t + 1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
    (box_compact N)).exists_bound_of_continuousOn (hD.comp (put_cont i)).continuousOn
  have hb : ∀ᵐ x ∂volume.restrict (box N), ∀ u ∈ Icc (t - 1) (t + 1),
      ‖D (put i x u)‖ ≤ C := by
    filter_upwards [ae_restrict_mem (box_compact N).measurableSet] with x hx
    exact fun u hu => hC (u, x) ⟨hu, hx⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (box N)) (F := fun u x => F (put i x u))
    (F' := fun u x => D (put i x u)) (bound := fun _ => C)
    hI (Eventually.of_forall fun u => (hc F hF u).aestronglyMeasurable)
    ((hc F hF t).continuousOn.integrableOn_compact (box_compact N))
    (hc D hD t).aestronglyMeasurable hb
    (integrableOn_const (box_compact N).measure_lt_top.ne)
    (Eventually.of_forall fun x u _ => hd x u)).2

lemma face_odd (i : Fin N) {F : Vec N → ℝ} (ho : Function.Odd F) :
    Function.Odd (face i F) := by
  intro t
  have h := (Measure.measurePreserving_neg (volume : Measure (Vec N))).setIntegral_preimage_emb
    (MeasurableEquiv.neg _).measurableEmbedding (fun x => F (put i x (-t))) (box N)
  have hneg : Neg.neg ⁻¹' (box N) = box N := by ext x; simp [box]
  have hp (x : Vec N) : put i (-x) (-t) = -put i x t := by
    ext j
    by_cases he : j = i <;> simp [he]
  rw [hneg] at h
  unfold face
  rw [← h, ← integral_neg]
  simp only [hp, ho _]

/-- The two faces contribute equally for an odd primitive. -/
lemma integral_deriv_eq_face (i : Fin N) {F D : Vec N → ℝ}
    (hF : Continuous F) (hD : Continuous D) (ho : Function.Odd F)
    (hd : ∀ x t, HasDerivAt (fun u => F (put i x u)) (D (put i x t)) t) :
    (∫ x in box N, D x) = face i F 1 := by
  rw [← resample i hD.continuousOn]
  change (∫ t in (-1:ℝ)..1, face i D t) / 2 = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => face_deriv i hF hD hd t)
    ((face_cont i hD).intervalIntegrable _ _), face_odd i ho 1]
  ring

section Coordinates

variable (A : Vec N →ₗ[ℝ] Vec k) (s : ℝ) (i : Fin N)

/-- Coordinate of the pullback of the projected point. -/
def pull (x : Vec N) : ℝ := ⟪A x, col A i⟫

/-- Negative first derivative of the weight in coordinate `i`. -/
def negD (x : Vec N) : ℝ := weight A s x * pull A i x / s

/-- Negative second derivative of the weight in coordinate `i`. -/
def negDD (x : Vec N) : ℝ :=
  weight A s x * ‖col A i‖ ^ 2 / s - weight A s x * pull A i x ^ 2 / s ^ 2

lemma pull_cont : Continuous (pull A i) :=
  A.continuous_of_finiteDimensional.inner continuous_const

lemma negD_cont : Continuous (negD A s i) :=
  ((weight_cont A s).mul (pull_cont A i)).div_const s

lemma negDD_cont : Continuous (negDD A s i) := by
  unfold negDD
  have hw := weight_cont A s
  have hc := pull_cont A i
  fun_prop

lemma put_deriv (x : Vec N) (t : ℝ) :
    HasDerivAt (fun u => A (put i x u)) (col A i) t := by
  have he (u : ℝ) : A (put i x u) = u • col A i + A (put i x 0) := by
    rw [put_decomp i x u, map_add, map_smul, col]
  rw [show (fun u => A (put i x u)) = _ from funext he]
  simpa using ((hasDerivAt_id' t).smul_const (col A i)).add_const (A (put i x 0))

lemma pull_deriv (x : Vec N) (t : ℝ) :
    HasDerivAt (fun u => pull A i (put i x u)) (‖col A i‖ ^ 2) t := by
  simpa only [pull, inner_zero_right, zero_add, real_inner_self_eq_norm_sq] using
    (put_deriv A i x t).inner ℝ (hasDerivAt_const t (col A i))

lemma weight_deriv (x : Vec N) (t : ℝ) :
    HasDerivAt (fun u => weight A s (put i x u)) (-negD A s i (put i x t)) t := by
  unfold weight negD pull
  convert ((put_deriv A i x t).norm_sq.neg.div_const (2*s)).exp using 1
  simp only [Pi.neg_apply, weight]
  ring

lemma negD_deriv (x : Vec N) (t : ℝ) :
    HasDerivAt (fun u => negD A s i (put i x u)) (negDD A s i (put i x t)) t := by
  convert ((weight_deriv A s i x t).mul (pull_deriv A i x t)).div_const s using 1
  · rfl
  unfold negD negDD
  ring

lemma mul_weight_deriv (x : Vec N) (t : ℝ) :
    HasDerivAt (fun u => put i x u i * weight A s (put i x u))
      (weight A s (put i x t) - put i x t i * negD A s i (put i x t)) t := by
  simpa only [put_apply, ite_true, one_mul, mul_neg, sub_eq_add_neg] using!
    (hasDerivAt_id' t).mul (weight_deriv A s i x t)

lemma box_integrable {F : Vec N → ℝ} (hF : Continuous F) : IntegrableOn F (box N) :=
  hF.continuousOn.integrableOn_compact (box_compact N)

lemma profile_deriv (t : ℝ) :
    HasDerivAt (profile A s i) (-(face i (negD A s i) t / mass A s)) t := by
  have h := (face_deriv i (F := weight A s) (D := fun x => -negD A s i x)
    (weight_cont A s) (negD_cont A s i).neg (weight_deriv A s i) t).div_const (mass A s)
  simpa only [face, profile, integral_neg, neg_div] using! h

lemma edge_integral :
    -deriv (profile A s i) 1 = (∫ x in box N, negDD A s i x) / mass A s := by
  have ho : Function.Odd (negD A s i) := by
    intro x
    simp only [negD, pull, weight, map_neg, norm_neg, inner_neg_left, mul_neg, neg_div]
  rw [(profile_deriv A s i 1).deriv, neg_neg,
    integral_deriv_eq_face i (negD_cont A s i) (negDD_cont A s i) ho (negD_deriv A s i)]

/-- The correction to the Gaussian curvature is a weighted second moment. -/
theorem edge_eq :
    -deriv (profile A s i) 1 = ‖col A i‖ ^ 2 / s -
      (∫ x in box N, weight A s x * pull A i x ^ 2) / mass A s / s ^ 2 := by
  have h₁ := box_integrable (((weight_cont A s).mul_const (‖col A i‖ ^ 2)).div_const s)
  have h₂ : IntegrableOn (fun x => weight A s x * pull A i x ^ 2 / s ^ 2) (box N) :=
    box_integrable (((weight_cont A s).mul ((pull_cont A i).pow 2)).div_const (s ^ 2))
  rw [edge_integral]
  unfold negDD
  rw [integral_sub h₁ h₂, integral_div, integral_mul_const, integral_div]
  change (mass A s * ‖col A i‖ ^ 2 / s - _ / _) / mass A s = _
  rw [sub_div, div_right_comm _ s (mass A s), mul_div_cancel_left₀ _ (mass_positive A s).ne',
    div_right_comm _ (s ^ 2) (mass A s)]

/-- Integrating the derivative of `x i * weight A s x` gives the deficit. -/
theorem deficit_eq :
    1 - profile A s i 1 =
      (∫ x in box N, weight A s x * (x i * pull A i x)) / mass A s / s := by
  have hc : Continuous (fun x : Vec N => x i) := by fun_prop
  have ho : Function.Odd (fun x : Vec N => x i * weight A s x) := by
    intro x
    simp [weight]
  have h := integral_deriv_eq_face i (hc.mul (weight_cont A s))
    ((weight_cont A s).sub (hc.mul (negD_cont A s i))) ho (mul_weight_deriv A s i)
  have hj : IntegrableOn (fun x => x i * negD A s i x) (box N) :=
    box_integrable (hc.mul (negD_cont A s i))
  simp only [Pi.sub_apply, Pi.mul_apply] at h
  rw [integral_sub (box_integrable (weight_cont A s)) hj] at h
  have he (x : Vec N) : x i * negD A s i x = weight A s x * (x i * pull A i x) / s := by
    unfold negD
    ring
  simp only [face, Pi.mul_apply, put_apply, ite_true, one_mul, he, integral_div] at h
  unfold profile
  rw [← h, sub_div, show (∫ x in box N, weight A s x) = mass A s from rfl,
    div_self (mass_positive A s).ne', sub_sub_cancel, div_right_comm]

lemma pull_eq (x : Vec N) : pull A i x = (A.adjoint (A x)) i := by
  rw [pull, col, ← LinearMap.adjoint_inner_left, EuclideanSpace.inner_single_right]
  simp

lemma sum_mul_pull (x : Vec N) :
    ∑ i, x i * pull A i x = ‖A x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left, PiLp.inner_apply]
  simp [pull_eq, RCLike.inner_apply]

end Coordinates

variable (S : Section N k)

lemma col_norm_sq (i : Fin N) : ‖col S.A.toEuclideanLin i‖ ^ 2 = S.ρ i := by
  have hc : col S.A.toEuclideanLin i = WithLp.toLp 2 (S.Aᵀ i) := by
    change WithLp.toLp 2 (S.A *ᵥ Pi.single i 1) = _
    rw [Matrix.mulVec_single_one]
    rfl
  rw [hc, EuclideanSpace.real_norm_sq_eq]
  simp [Section.ρ, Section.P, Matrix.mul_apply, sq]

lemma apply_adjoint (y : Vec k) :
    S.A.toEuclideanLin (S.A.toEuclideanLin.adjoint y) = y := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  change ((Matrix.toLpLin 2 2 S.A).comp (Matrix.toLpLin 2 2 S.Aᵀ)) y = y
  rw [← Matrix.toLpLin_mul, S.rows, Matrix.toLpLin_one, LinearMap.id_apply]

lemma sum_pull_sq (x : Vec N) :
    ∑ i, pull S.A.toEuclideanLin i x ^ 2 = ‖S.A.toEuclideanLin x‖ ^ 2 := by
  simp only [pull_eq]
  rw [← EuclideanSpace.real_norm_sq_eq, ← real_inner_self_eq_norm_sq,
    LinearMap.adjoint_inner_left, apply_adjoint, real_inner_self_eq_norm_sq]

lemma sum_weighted (A : Vec N →ₗ[ℝ] Vec k) (s : ℝ) (f : Fin N → Vec N → ℝ)
    (hc : ∀ i, Continuous (f i)) (he : ∀ x, ∑ i, f i x = ‖A x‖ ^ 2) :
    (∑ i, ∫ x in box N, weight A s x * f i x) =
      ∫ x in box N, weight A s x * ‖A x‖ ^ 2 := by
  have hi (i : Fin N) : IntegrableOn (fun x => weight A s x * f i x) (box N) :=
    box_integrable ((weight_cont A s).mul (hc i))
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  simp only [← Finset.mul_sum, he]

variable {s : ℝ}

/-- Dropping the nonnegative second moment gives the upper bound, also for zero columns. -/
theorem edge_le (s : ℝ) (i : Fin N) :
    -deriv (profile S.A.toEuclideanLin s i) 1 ≤ S.ρ i / s := by
  rw [edge_eq, col_norm_sq]
  apply sub_le_self
  refine div_nonneg (div_nonneg (integral_nonneg fun x => ?_)
    (mass_positive _ _).le) (sq_nonneg _)
  exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-- The sum of the negative endpoint derivatives is the negative normalized Laplacian. -/
theorem sum_edge (s : ℝ) :
    (∑ i, -deriv (profile S.A.toEuclideanLin s i) 1) =
      HeatPeak.J (cube N) (fun x => ‖S.A.toEuclideanLin x‖ ^ 2) k s := by
  have h := sum_weighted S.A.toEuclideanLin s (fun i x => pull S.A.toEuclideanLin i x ^ 2)
    (fun i => (pull_cont _ _).pow 2) (sum_pull_sq S)
  simp only [edge_eq, col_norm_sq, Finset.sum_sub_distrib, ← Finset.sum_div, S.sum_ρ, h]
  rfl

/-- The first moment identity, expressed with the same heat parameter as `sum_edge`. -/
theorem sum_deficit_of_ne_zero (hs : s ≠ 0) :
    (∑ i, (1 - profile S.A.toEuclideanLin s i 1)) =
      (k : ℝ) - s * HeatPeak.J (cube N) (fun x => ‖S.A.toEuclideanLin x‖ ^ 2) k s := by
  have h := sum_weighted S.A.toEuclideanLin s (fun i x => x i * pull S.A.toEuclideanLin i x)
    (fun i => Continuous.mul (by fun_prop) (pull_cont _ _)) (sum_mul_pull _)
  simp only [deficit_eq, ← Finset.sum_div, h]
  change _ = (k : ℝ) - s * (k / s -
    (∫ x in box N, weight S.A.toEuclideanLin s x * ‖S.A.toEuclideanLin x‖ ^ 2) /
      mass S.A.toEuclideanLin s / s ^ 2)
  rw [mul_sub, mul_div_cancel₀ _ hs, sub_sub_cancel]
  field_simp

/-- The form of the deficit sum used by the positive-time profile estimates. -/
theorem sum_deficit (hs : 0 < s) :
    (∑ i, (1 - profile S.A.toEuclideanLin s i 1)) =
      (k : ℝ) - s * HeatPeak.J (cube N) (fun x => ‖S.A.toEuclideanLin x‖ ^ 2) k s :=
  sum_deficit_of_ne_zero S hs.ne'

end CubeSections.HeatSums

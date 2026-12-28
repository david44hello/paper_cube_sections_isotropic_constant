-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
public import CubeSections.Law
public import CubeSections.Inputs.Published

@[expose] public section
noncomputable section

namespace CubeSections.FirstBL
open Real Matrix MeasureTheory Set
open scoped InnerProductSpace Matrix

/-- The one-dimensional factor in the first energy bound of §4. -/
def F (c β t : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, exp (-t^2 * ((1-u^2) * (β-u^2*(1-u^2)/(2*c))) / c)

variable {N k : ℕ} (S : Section N k)

/-! ### The normalized coordinate vectors in the intrinsic Euclidean space -/

theorem c_pos (hm : S.m < 1) (i : Fin N) : 0 < 1-S.ρ i :=
  sub_pos.mpr ((S.ρ_le_m i).trans_lt hm)

theorem sum_c : (∑ i, (1-S.ρ i)) = ((N-k : ℕ) : ℝ) := by
  rw [Finset.sum_sub_distrib, S.sum_ρ, Nat.cast_sub S.hdim.le]
  simp

def row (i : Fin N) : E (N-k) := WithLp.toLp 2 (S.Q i)

def direction (i : Fin N) : E (N-k) := (√(1-S.ρ i))⁻¹ • row S i

theorem row_norm (i : Fin N) : ‖row S i‖ = √(1-S.ρ i) := by
  have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M i i) S.Q_projection
  have he : ‖row S i‖^2 = 1-S.ρ i := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.one_apply_eq, row, WithLp.ofLp_toLp, Section.ρ, Section.P, sq] using h
  rw [← he, Real.sqrt_sq (norm_nonneg _)]

theorem row_inner (i : Fin N) (x : E (N-k)) : ⟪row S i, x⟫_ℝ = S.X x i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, ← S.Q_apply, dotProduct_comm]
  simp [row, Matrix.mulVec, dotProduct]

theorem direction_norm (hm : S.m < 1) (i : Fin N) : ‖direction S i‖ = 1 := by
  rw [direction, norm_smul, row_norm, Real.norm_eq_abs, abs_of_pos
    (inv_pos.mpr (Real.sqrt_pos.mpr (c_pos S hm i))),
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (c_pos S hm i)).ne']

theorem coord_eq (hm : S.m < 1) (i : Fin N) (x : E (N-k)) :
    √(1-S.ρ i) * ⟪direction S i, x⟫_ℝ = S.X x i := by
  rw [direction, real_inner_smul_left, row_inner, mul_inv_cancel_left₀
    (Real.sqrt_pos.mpr (c_pos S hm i)).ne']

theorem resolve (hm : S.m < 1) (x : E (N-k)) :
    ∑ i, ((1-S.ρ i) * ⟪direction S i, x⟫_ℝ) • direction S i = x := by
  calc
    _ = ∑ i, S.X x i • row S i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← coord_eq S hm i x, direction, smul_smul]
      congr 1
      have hp := Real.sqrt_pos.mpr (c_pos S hm i)
      generalize ⟪(√(1-S.ρ i))⁻¹ • row S i, x⟫_ℝ = z
      field_simp
      rw [Real.sq_sqrt (c_pos S hm i).le, mul_comm]
    _ = x := by
      apply WithLp.ofLp_injective 2
      rw [WithLp.ofLp_sum, ← S.Q_apply]
      have he : S.Qᵀ *ᵥ (S.Q *ᵥ x.ofLp) = x.ofLp := by
        rw [Matrix.mulVec_mulVec, S.Q_orth, Matrix.one_mulVec]
      refine Eq.trans ?_ he
      funext j
      simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        row, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Geometric BL in the coordinates of the given section. The functions on the
line may have arbitrary support. Restriction to the section can only decrease
the integral of the nonnegative product. -/
theorem section_product_le (hBL : Published.GeometricBL) (hm : S.m < 1)
    (g : Fin N → ℝ → ℝ) (hg : ∀ i u, 0 ≤ g i u) (hgm : ∀ i, Measurable (g i))
    (hgi : ∀ i, Integrable (g i)) :
    (∫ x, ∏ i, (g i (S.X x i)) ^ (1-S.ρ i) ∂S.law) ≤
      (∏ i, ((√(1-S.ρ i))⁻¹ * ∫ u, g i u) ^ (1-S.ρ i)) / S.vol := by
  let f (i : Fin N) (z : ℝ) := g i (√(1-S.ρ i) * z)
  have hf (i : Fin N) (z : ℝ) : 0 ≤ f i z := hg _ _
  have hfm (i : Fin N) : Measurable (f i) := (hgm i).comp (by fun_prop)
  have hfi (i : Fin N) : Integrable (f i) :=
    (hgi i).comp_mul_left' (Real.sqrt_pos.mpr (c_pos S hm i)).ne'
  obtain ⟨hi, he⟩ := hBL (direction S) (fun i => 1-S.ρ i)
    (direction_norm S hm) (c_pos S hm) (resolve S hm) f hf hfm hfi
  have hline (i : Fin N) : (∫ u, f i u) = (√(1-S.ρ i))⁻¹ * ∫ u, g i u := by
    rw [show f i = (fun z => g i (√(1-S.ρ i) * z)) from rfl,
        Measure.integral_comp_mul_left, smul_eq_mul,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  simp_rw [hline] at he
  simp only [f, coord_eq S hm] at hi he
  rw [S.law_integral]
  refine div_le_div_of_nonneg_right ((setIntegral_le_integral hi ?_).trans he) S.vol_pos.le
  exact ae_of_all _ fun x => Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hg _ _) _

/-! ### Symmetrization on the line -/

def density (c β t u : ℝ) : ℝ :=
  exp (-t^2 * ((1-u^2) * (β-u^2*(1-u^2)/(2*c))) / c)

theorem density_continuous (c β t : ℝ) : Continuous (density c β t) := by
  unfold density
  fun_prop

theorem F_pos (c β t : ℝ) : 0 < F c β t :=
  intervalIntegral.integral_pos zero_lt_one (density_continuous c β t).continuousOn
    (fun _ _ => (exp_pos _).le) ⟨0, ⟨le_rfl, zero_le_one⟩, exp_pos _⟩

def line (c β t : ℝ) (v : ℝ → ℝ) (u : ℝ) : ℝ :=
  exp ((1-u^2) * (t * v u - β * t^2) / c)

theorem measurable_line (c β t : ℝ) {v : ℝ → ℝ} (hv : Measurable v) :
    Measurable (line c β t v) := by
  unfold line
  fun_prop

theorem pair_le (c β t : ℝ) {v : ℝ → ℝ} (u : ℝ)
    (ho : v (-u) = -v u) (hb : |v u| ≤ |u|) :
    line c β t v (-u) + line c β t v u ≤ 2 * density c β t u := by
  let a := -(1-u^2) * β * t^2 / c
  let b := (1-u^2) * t / c
  have h₁ : line c β t v (-u) = exp a * exp (-(b * v u)) := by
    rw [line, ho, ← exp_add]
    congr 1
    dsimp [a, b]
    ring
  have h₂ : line c β t v u = exp a * exp (b * v u) := by
    rw [line, ← exp_add]
    congr 1
    dsimp [a, b]
    ring
  calc
    _ = 2 * (exp a * cosh (b * v u)) := by rw [h₁, h₂, cosh_eq]; ring
    _ ≤ 2 * (exp a * exp ((b * v u)^2 / 2)) := by
      gcongr
      exact cosh_le_exp_half_sq _
    _ ≤ 2 * (exp a * exp ((b * u)^2 / 2)) := by
      rw [mul_pow, mul_pow]
      have hs : (v u)^2 ≤ u^2 := sq_le_sq.mpr hb
      gcongr 2 * (exp a * exp (b^2 * ?_ / 2))
    _ = _ := by
      rw [← exp_add, density]
      congr 2
      dsimp [a, b]
      simp only [div_eq_mul_inv, _root_.mul_inv_rev]
      ring

theorem integrableOn_line (c β t : ℝ) {v : ℝ → ℝ} (hv : Measurable v)
    (ho : ∀ u, v (-u) = -v u) (hb : ∀ u, |v u| ≤ |u|) (a b : ℝ) :
    IntegrableOn (line c β t v) (Icc a b) := by
  have hc : Continuous (fun u => 2 * density c β t u) :=
    continuous_const.mul (density_continuous _ _ _)
  apply (hc.continuousOn.integrableOn_compact (isCompact_Icc (a := a) (b := b))).mono'
    (measurable_line c β t hv).aestronglyMeasurable
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_pos (show 0 < line c β t v u from exp_pos _)]
  exact (le_add_of_nonneg_left (show 0 ≤ line c β t v (-u) from (exp_pos _).le)).trans
    (pair_le c β t u (ho u) (hb u))

theorem integral_line_le (c β t : ℝ) {v : ℝ → ℝ} (hv : Measurable v)
    (ho : ∀ u, v (-u) = -v u) (hb : ∀ u, |v u| ≤ |u|) :
    (∫ u in (-1:ℝ)..1, line c β t v u) ≤ 2 * F c β t := by
  have hi (a b : ℝ) (hab : a ≤ b) : IntervalIntegrable (line c β t v) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (integrableOn_line c β t hv ho hb a b)
  have hl := hi (-1) 0 (by norm_num)
  have hr := hi 0 1 zero_le_one
  have hn : IntervalIntegrable (fun u => line c β t v (-u)) volume 0 1 := by
    simpa only [neg_zero, neg_neg] using (IntervalIntegrable.iff_comp_neg).mp hl.symm
  have hc : Continuous (fun u => 2 * density c β t u) :=
    continuous_const.mul (density_continuous _ _ _)
  calc
    _ = ∫ u in (0:ℝ)..1, line c β t v (-u) + line c β t v u := by
      rw [intervalIntegral.integral_add hn hr, intervalIntegral.integral_comp_neg,
        neg_zero, intervalIntegral.integral_add_adjacent_intervals hl hr]
    _ ≤ ∫ u in (0:ℝ)..1, 2 * density c β t u :=
      intervalIntegral.integral_mono_on zero_le_one (hn.add hr)
        (hc.intervalIntegrable _ _) fun u _ => pair_le c β t u (ho u) (hb u)
    _ = 2 * F c β t := intervalIntegral.integral_const_mul _ _

/-- The first BL bound before symmetrization, with the exact Jacobians. -/
theorem energy_lines (hBL : Published.GeometricBL) (hm : S.m < 1)
    (v : Fin N → ℝ → ℝ) (hv : ∀ i, Measurable (v i))
    (ho : ∀ i u, v i (-u) = -v i u) (hb : ∀ i u, |v i u| ≤ |u|)
    (β : ℝ) (t : Fin N → ℝ) :
    (∫ x, exp (∑ i, (1 - (S.X x i)^2) * (t i * v i (S.X x i) - β * (t i)^2)) ∂S.law)
    ≤ (∏ i, ((√(1-S.ρ i))⁻¹ * ∫ u in (-1:ℝ)..1, line (1-S.ρ i) β (t i) (v i) u)
        ^ (1-S.ρ i)) / S.vol := by
  let g (i : Fin N) := (Icc (-1:ℝ) 1).indicator (line (1-S.ρ i) β (t i) (v i))
  have hg (i : Fin N) (u : ℝ) : 0 ≤ g i u :=
    Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _
  have hgm (i : Fin N) : Measurable (g i) :=
    (measurable_line _ _ _ (hv i)).indicator measurableSet_Icc
  have hgi (i : Fin N) : Integrable (g i) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_line _ _ _ (hv i) (ho i) (hb i) _ _)
  have h := section_product_le S hBL hm g hg hgm hgi
  have he (i : Fin N) : (∫ u, g i u) = ∫ u in (-1:ℝ)..1, line (1-S.ρ i) β (t i) (v i) u := by
    unfold g
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  simp_rw [he] at h
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h
  filter_upwards [S.ae_open] with x hx
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hxi : S.X x i ∈ Icc (-1:ℝ) 1 := abs_le.mp (hx i).le
  unfold g
  rw [Set.indicator_of_mem hxi, line, ← Real.exp_mul, div_mul_cancel₀ _ (c_pos S hm i).ne']

/-! ### Cost of the one-dimensional changes of variables -/

theorem jacobian_le {c : ℝ} (hc : 0 < c) :
    ((√c)⁻¹) ^ c ≤ exp ((1-c)/2) := by
  have h := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (inv_pos.mpr hc)) hc.le
  rw [Real.log_inv, sub_mul, inv_mul_cancel₀ hc.ne', one_mul] at h
  rw [Real.rpow_def_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hc)), Real.log_inv,
    Real.log_sqrt hc.le, Real.exp_le_exp]
  linarith

theorem jacobian_prod_le (hm : S.m < 1) :
    (∏ i, ((√(1-S.ρ i))⁻¹) ^ (1-S.ρ i)) ≤ exp ((k:ℝ)/2) := by
  rw [← S.sum_ρ, Finset.sum_div, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  simpa only [sub_sub_cancel] using jacobian_le (c_pos S hm i)

theorem integral_line_nonneg (c β t : ℝ) (v : ℝ → ℝ) :
    0 ≤ ∫ u in (-1:ℝ)..1, line c β t v u :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ => (exp_pos _).le

theorem factor_le {c : ℝ} (hc : 0 < c) (β t : ℝ) {v : ℝ → ℝ} (hv : Measurable v)
    (ho : ∀ u, v (-u) = -v u) (hb : ∀ u, |v u| ≤ |u|) :
    ((√c)⁻¹ * ∫ u in (-1:ℝ)..1, line c β t v u) ^ c ≤
      ((√c)⁻¹) ^ c * ((2:ℝ)^c * F c β t ^ c) := by
  rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (F_pos c β t).le,
      ← Real.mul_rpow (by positivity : 0 ≤ (√c)⁻¹) (mul_nonneg (by norm_num) (F_pos c β t).le)]
  exact Real.rpow_le_rpow (mul_nonneg (by positivity) (integral_line_nonneg _ _ _ _))
    (mul_le_mul_of_nonneg_left (integral_line_le c β t hv ho hb) (by positivity)) hc.le

/-- Equation (energy-first) of §4. No relation among the parameters `t i` and
no lower bound on `β` is required for this first application of BL. -/
theorem energy_first (hBL : Published.GeometricBL) (hm : S.m < 1)
    (v : Fin N → ℝ → ℝ) (hv : ∀ i, Measurable (v i))
    (ho : ∀ i u, v i (-u) = -v i u) (hb : ∀ i u, |v i u| ≤ |u|)
    (β : ℝ) (t : Fin N → ℝ) :
    (∫ x, exp (∑ i, (1 - (S.X x i)^2) * (t i * v i (S.X x i) - β * (t i)^2)) ∂S.law)
    ≤ (2:ℝ)^(N-k) / S.vol * exp ((k:ℝ)/2) *
        ∏ i, F (1-S.ρ i) β (t i) ^ (1-S.ρ i) := by
  refine (energy_lines S hBL hm v hv ho hb β t).trans ?_
  calc
    _ ≤ (∏ i, ((√(1-S.ρ i))⁻¹) ^ (1-S.ρ i) *
          ((2:ℝ)^(1-S.ρ i) * F (1-S.ρ i) β (t i) ^ (1-S.ρ i))) / S.vol := by
      refine div_le_div_of_nonneg_right (Finset.prod_le_prod₀ ?_ ?_) S.vol_pos.le
      · exact fun i _ => Real.rpow_nonneg
          (mul_nonneg (by positivity) (integral_line_nonneg _ _ _ _)) _
      · exact fun i _ => factor_le (c_pos S hm i) β (t i) (hv i) (ho i) (hb i)
    _ = (2:ℝ)^(N-k) / S.vol * (∏ i, ((√(1-S.ρ i))⁻¹) ^ (1-S.ρ i)) *
        ∏ i, F (1-S.ρ i) β (t i) ^ (1-S.ρ i) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        ← Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2), sum_c S, Real.rpow_natCast]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (jacobian_prod_le S hm)
        (div_nonneg (by positivity) S.vol_pos.le))
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (F_pos _ _ _).le _)

/-! ### Properties of the factors for the subsequent integration -/

theorem F_nonneg (c β t : ℝ) : 0 ≤ F c β t := (F_pos c β t).le

@[simp] theorem F_zero (c β : ℝ) : F c β 0 = 1 := by
  simp [F]

theorem F_even (c β : ℝ) : Function.Even (F c β) := by
  intro t
  simp only [F, neg_sq]

theorem F_continuous (c β : ℝ) : Continuous (F c β) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := density c β)
  unfold Function.uncurry density
  fun_prop

theorem F_measurable (c β : ℝ) : Measurable (F c β) := (F_continuous c β).measurable

/-- The lower bound on B from the line following (energy-first). -/
theorem B_lower {c β α u : ℝ} (hc : 0 < c) (ha : 0 ≤ α)
    (hβ : α ≤ β - 1/(8*c)) (hu : u ∈ Icc (0:ℝ) 1) :
    α * (1-u) ≤ (1-u^2) * (β-u^2*(1-u^2)/(2*c)) := by
  have hw : u^2 ≤ u := pow_two u ▸ mul_le_of_le_one_right hu.1 hu.2
  have hq : u^2*(1-u^2)/(2*c) ≤ 1/(8*c) := by
    calc
      _ ≤ (1/4)/(2*c) :=
        div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (u^2 - 1/2)]) (by positivity)
      _ = _ := by ring
  rw [mul_comm α]
  exact mul_le_mul (sub_le_sub_left hw _) (hβ.trans (sub_le_sub_left hq _)) ha
    (sub_nonneg.mpr (hw.trans hu.2))

theorem B_lower_section (hm : S.m < 1) {β α : ℝ} (ha : 0 ≤ α)
    (hβ : α ≤ β - 1/(8*(1-S.m))) (i : Fin N) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    α * (1-u) ≤ (1-u^2) * (β-u^2*(1-u^2)/(2*(1-S.ρ i))) := by
  apply B_lower (c_pos S hm i) ha _ hu
  exact hβ.trans (sub_le_sub_left (one_div_le_one_div_of_le
    (mul_pos (by norm_num) (sub_pos.mpr hm))
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (S.ρ_le_m i) _) (by norm_num))) _)

/-! ### Connection with the Gaussian exponent -/

/-- The linear and quadratic forms for b = A W v and U = A W Aᵀ. -/
theorem exponent_eq_sum (A : Matrix (Fin k) (Fin N) ℝ) (w v : Fin N → ℝ)
    (β : ℝ) (θ : Fin k → ℝ) :
    θ ⬝ᵥ ((A * Tangent.W w) *ᵥ v) - β * (θ ⬝ᵥ (Tangent.U A w *ᵥ θ)) =
      ∑ i, w i * ((Aᵀ *ᵥ θ) i * v i - β * ((Aᵀ *ᵥ θ) i)^2) := by
  rw [Tangent.U, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec θ A, Matrix.dotProduct_mulVec θ A]
  simp only [Tangent.W, Matrix.mulVec_transpose, dotProduct, Matrix.mulVec_diagonal,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Specialization to the paper's parameters t = Aᵀ θ. -/
theorem energy_first_matrix (hBL : Published.GeometricBL) (hm : S.m < 1)
    (v : Fin N → ℝ → ℝ) (hv : ∀ i, Measurable (v i))
    (ho : ∀ i u, v i (-u) = -v i u) (hb : ∀ i u, |v i u| ≤ |u|)
    (β : ℝ) (θ : E k) :
    (∫ x, exp (θ.ofLp ⬝ᵥ ((S.A * Tangent.W (fun i => 1 - (S.X x i)^2)) *ᵥ
        (fun i => v i (S.X x i))) -
        β * (θ.ofLp ⬝ᵥ (Tangent.U S.A (fun i => 1 - (S.X x i)^2) *ᵥ θ.ofLp))) ∂S.law)
    ≤ (2:ℝ)^(N-k) / S.vol * exp ((k:ℝ)/2) *
        ∏ i, F (1-S.ρ i) β (S.Aᵀ.toEuclideanLin θ i) ^ (1-S.ρ i) := by
  simp_rw [exponent_eq_sum]
  exact energy_first S hBL hm v hv ho hb β (S.Aᵀ *ᵥ θ.ofLp)

/-- Integrability under the actual section law, independent of BL or oddness. -/
theorem integrable_energy (v : Fin N → ℝ → ℝ) (hv : ∀ i, Measurable (v i))
    (hb : ∀ i u, |v i u| ≤ |u|) (β : ℝ) (t : Fin N → ℝ) :
    Integrable (fun x => exp (∑ i, (1 - (S.X x i)^2) *
      (t i * v i (S.X x i) - β * (t i)^2))) S.law := by
  have hx (i : Fin N) : Measurable (fun x => S.X x i) :=
    (measurable_pi_apply i).comp S.measurable_X
  have hy (i : Fin N) : Measurable (fun x => v i (S.X x i)) := (hv i).comp (hx i)
  refine (integrable_const (exp (∑ i, (|t i| + |β| * (t i)^2)))).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    fun_prop
  filter_upwards [S.ae_open] with x h
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), Real.exp_le_exp]
  refine Finset.sum_le_sum fun i _ => ?_
  have h₁ : 0 ≤ 1-(S.X x i)^2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr (h i).le)
  have h₂ : t i * v i (S.X x i) ≤ |t i| :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) ((hb i _).trans (h i).le))
  have h₃ : -β * (t i)^2 ≤ |β| * (t i)^2 :=
    mul_le_mul_of_nonneg_right (neg_le_abs _) (sq_nonneg _)
  calc
    _ ≤ (1-(S.X x i)^2) * (|t i| + |β| * (t i)^2) := by
      apply mul_le_mul_of_nonneg_left _ h₁
      rw [sub_eq_add_neg, ← neg_mul]
      exact add_le_add h₂ h₃
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (sub_le_self _ (sq_nonneg _))

end CubeSections.FirstBL

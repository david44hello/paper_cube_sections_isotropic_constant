-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
public import CubeSections.Inputs.Published

@[expose] public section
noncomputable section

namespace CubeSections.SecondBL

open Real Matrix MeasureTheory
open scoped Matrix RealInnerProductSpace

variable {N k : ℕ}

/-- Restrict to the positive weights before applying the published inequality.
The inactive indices contribute zero to the resolution and one to both products. -/
private theorem geometricBL_nonneg (hBL : Published.GeometricBL)
    (v : Fin N → E k) (w : Fin N → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 < w i → ‖v i‖ = 1)
    (hid : ∀ y : E k, ∑ i, (w i * ⟪v i, y⟫) • v i = y)
    (f : Fin N → ℝ → ℝ)
    (hf : ∀ i, 0 < w i → ∀ t, 0 ≤ f i t)
    (hmeas : ∀ i, 0 < w i → Measurable (f i))
    (hint : ∀ i, 0 < w i → Integrable (f i)) :
    Integrable (fun y : E k => ∏ i, (f i ⟪v i, y⟫) ^ w i) ∧
      (∫ y : E k, ∏ i, (f i ⟪v i, y⟫) ^ w i) ≤ ∏ i, (∫ t, f i t) ^ w i := by
  let e := (Fintype.equivFin {i // 0 < w i}).symm
  let a := fun j => (e j).val
  have ha : Function.Injective a := Subtype.val_injective.comp e.injective
  have hp (j) : 0 < w (a j) := (e j).property
  have hz (i) (hi : i ∉ Set.range a) : w i = 0 := by
    symm
    apply (hw i).eq_or_lt.resolve_right
    intro h
    exact hi ⟨e.symm ⟨i, h⟩, by simp [a]⟩
  have hsum (y : E k) : ∑ j, (w (a j) * ⟪v (a j), y⟫) • v (a j) = y := by
    refine Eq.trans (Fintype.sum_of_injective a ha _
      (fun i => (w i * ⟪v i, y⟫) • v i) ?_ (fun _ => rfl)) (hid y)
    intro i hi
    simp [hz i hi]
  have hprod (g : Fin N → ℝ) : (∏ j, g (a j) ^ w (a j)) = ∏ i, g i ^ w i := by
    refine Fintype.prod_of_injective a ha _ _ ?_ (fun _ => rfl)
    intro i hi
    simp [hz i hi]
  have h := hBL (fun j => v (a j)) (fun j => w (a j)) (fun j => hv _ (hp j)) hp
    hsum (fun j => f (a j)) (fun j => hf _ (hp j)) (fun j => hmeas _ (hp j))
    (fun j => hint _ (hp j))
  have heq (y : E k) := hprod (fun i => f i ⟪v i, y⟫)
  simp only [heq, hprod (fun i => ∫ t, f i t)] at h
  exact h

variable (S : Section N k)

/-- Definitionally the column of the linear map in the endpoint notation. -/
def col (i : Fin N) : E k := S.A.toEuclideanLin (EuclideanSpace.single i 1)

theorem col_apply (i : Fin N) (j : Fin k) : col S i j = S.A j i := by
  change (S.A *ᵥ Pi.single i 1) j = _
  rw [Matrix.mulVec_single_one]
  rfl

theorem norm_col_sq (i : Fin N) : ‖col S i‖ ^ 2 = S.ρ i := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [col_apply, Section.ρ, Section.P, Matrix.mul_apply, sq]

theorem norm_col (i : Fin N) : ‖col S i‖ = √(S.ρ i) := by
  rw [← norm_col_sq, Real.sqrt_sq (norm_nonneg _)]

theorem col_zero {i : Fin N} (hi : S.ρ i = 0) : col S i = 0 := by
  rw [← norm_eq_zero, norm_col, hi, Real.sqrt_zero]

theorem inner_col (i : Fin N) (y : E k) :
    ⟪col S i, y⟫ = S.Aᵀ.toEuclideanLin y i := by
  rw [col, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.adjoint_inner_right,
    EuclideanSpace.inner_single_left, map_one, one_mul]

theorem sum_col (y : E k) : ∑ i, ⟪col S i, y⟫ • col S i = y := by
  have h : S.A.toEuclideanLin (S.Aᵀ.toEuclideanLin y) = y := by
    change ((Matrix.toLpLin 2 2 S.A).comp (Matrix.toLpLin 2 2 S.Aᵀ)) y = y
    rw [← Matrix.toLpLin_mul, S.rows, Matrix.toLpLin_one, LinearMap.id_apply]
  refine Eq.trans ?_ h
  simp_rw [inner_col, col, ← map_smul, ← map_sum]
  congr 1
  ext j
  simp [Pi.single_apply]

/-- Zero at an inactive column. -/
def direction (i : Fin N) : E k := (√(S.ρ i))⁻¹ • col S i

theorem norm_direction (i : Fin N) (hi : 0 < S.ρ i) : ‖direction S i‖ = 1 := by
  rw [direction, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    norm_col, inv_mul_cancel₀ (Real.sqrt_pos.mpr hi).ne']

theorem resolution (y : E k) :
    ∑ i, (S.ρ i * ⟪direction S i, y⟫) • direction S i = y := by
  refine Eq.trans ?_ (sum_col S y)
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (S.ρ_nonneg i).eq_or_lt with hi | hi
  · simp [hi.symm, col_zero S hi.symm]
  rw [direction, real_inner_smul_left, smul_smul]
  have hs := Real.sqrt_pos.mpr hi
  congr 1
  field_simp
  rw [Real.sq_sqrt hi.le]

variable (F : Fin N → ℝ → ℝ)

/-- The integrand defining Jᵢ. Only used with positive ρᵢ. -/
def scaled (i : Fin N) (z : ℝ) : ℝ :=
  (F i (√(S.ρ i) * z)) ^ ((1 - S.ρ i) / S.ρ i)

/-- The product on the right of the first exponential estimate. -/
def product (y : E k) : ℝ := ∏ i, (F i ⟪col S i, y⟫) ^ (1 - S.ρ i)

theorem product_eq (y : E k) :
    product S F y = ∏ i, (F i (S.Aᵀ.toEuclideanLin y i)) ^ (1 - S.ρ i) := by
  simp only [product, inner_col]

theorem scaled_measurable (hmeas : ∀ i, Measurable (F i)) (i : Fin N) :
    Measurable (scaled S F i) :=
  ((hmeas i).comp (measurable_const.mul measurable_id)).pow_const _

theorem scaled_nonneg (hf : ∀ i t, 0 ≤ F i t) (i : Fin N) (z : ℝ) :
    0 ≤ scaled S F i z := Real.rpow_nonneg (hf i _) _

theorem product_nonneg (hf : ∀ i t, 0 ≤ F i t) (y : E k) :
    0 ≤ product S F y := Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hf i _) _

theorem scaled_prod_eq (hf : ∀ i t, 0 ≤ F i t) (h0 : ∀ i, F i 0 = 1) (y : E k) :
    (∏ i, (scaled S F i ⟪direction S i, y⟫) ^ S.ρ i) = product S F y := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases (S.ρ_nonneg i).eq_or_lt with hi | hi
  · simp [hi.symm, col_zero S hi.symm, h0 i]
  rw [scaled, direction, real_inner_smul_left, mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hi).ne',
    ← Real.rpow_mul (hf i _), div_mul_cancel₀ _ hi.ne']

variable (hBL : Published.GeometricBL) (hf : ∀ i t, 0 ≤ F i t)
  (hmeas : ∀ i, Measurable (F i)) (h0 : ∀ i, F i 0 = 1)
  (hint : ∀ i, 0 < S.ρ i → Integrable (scaled S F i))

include hBL hf hmeas h0 hint in
/-- The second geometric Brascamp–Lieb estimate with the individual Jᵢ factors. -/
private theorem product_bl :
    Integrable (product S F) ∧
      (∫ y, product S F y) ≤ ∏ i, (∫ z, scaled S F i z) ^ S.ρ i := by
  have h := geometricBL_nonneg hBL (direction S) S.ρ S.ρ_nonneg (norm_direction S)
    (resolution S) (scaled S F) (fun i _ => scaled_nonneg S F hf i)
    (fun i _ => scaled_measurable S F hmeas i) hint
  simp_rw [scaled_prod_eq S F hf h0] at h
  exact h

include hBL hf hmeas h0 hint in
theorem product_integrable : Integrable (product S F) :=
  (product_bl S F hBL hf hmeas h0 hint).1

include hBL hf hmeas h0 hint in
theorem integral_product_le_prod :
    (∫ y, product S F y) ≤ ∏ i, (∫ z, scaled S F i z) ^ S.ρ i :=
  (product_bl S F hBL hf hmeas h0 hint).2

include hBL hf hmeas h0 hint in
theorem integral_product_le {J : ℝ} (hJ : 0 < J)
    (hbound : ∀ i, 0 < S.ρ i → (∫ z, scaled S F i z) ≤ J) :
    (∫ y, product S F y) ≤ J ^ k := by
  refine (integral_product_le_prod S F hBL hf hmeas h0 hint).trans ?_
  rw [← Real.rpow_natCast, ← S.sum_ρ, Real.rpow_sum_of_pos hJ]
  refine Finset.prod_le_prod₀
    (fun i _ => Real.rpow_nonneg (integral_nonneg (scaled_nonneg S F hf i)) _) ?_
  intro i _
  rcases (S.ρ_nonneg i).eq_or_lt with hi | hi
  · simp [hi.symm]
  exact Real.rpow_le_rpow (integral_nonneg (scaled_nonneg S F hf i)) (hbound i hi) hi.le

section Tonelli

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  {g : Ω → E k → ℝ} {B : E k → ℝ}

/-- The extended-integral formulation of the domination requires no separate
hypothesis on the integrability of the sections. -/
theorem tonelli_integrable (hg : Measurable (Function.uncurry g))
    (hn : ∀ x y, 0 ≤ g x y) (hB : Integrable B)
    (hdom : ∀ᵐ y, (∫⁻ x, ENNReal.ofReal (g x y) ∂μ) ≤ ENNReal.ofReal (B y)) :
    Integrable (Function.uncurry g) (μ.prod volume) := by
  refine ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (f := Function.uncurry g)
    (Filter.Eventually.of_forall fun p => hn p.1 p.2)).mpr ?_⟩
  rw [lintegral_prod_symm' _ hg.ennreal_ofReal]
  refine lt_of_le_of_lt (lintegral_mono_ae hdom) ?_
  exact lt_of_le_of_lt (lintegral_mono fun y =>
    ENNReal.ofReal_le_ofReal (le_abs_self (B y)))
    ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y =>
      abs_nonneg (B y))).mp hB.abs.hasFiniteIntegral)

/-- Domination of the real section expectation gives its integrability on the
normal space. For exchanging the integrals one also needs finite sections. -/
theorem expectation_integrable_of_le (hg : Measurable (Function.uncurry g))
    (hn : ∀ x y, 0 ≤ g x y) (hB : Integrable B)
    (hdom : ∀ᵐ y, (∫ x, g x y ∂μ) ≤ B y) :
    Integrable (fun y => ∫ x, g x y ∂μ) := by
  refine hB.mono' hg.stronglyMeasurable.integral_prod_left.aestronglyMeasurable ?_
  filter_upwards [hdom] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => hn x y)]
  exact hy

theorem joint_integrable_of_le (hg : Measurable (Function.uncurry g))
    (hn : ∀ x y, 0 ≤ g x y) (hB : Integrable B)
    (hsec : ∀ᵐ y, Integrable (fun x => g x y) μ)
    (hdom : ∀ᵐ y, (∫ x, g x y ∂μ) ≤ B y) :
    Integrable (Function.uncurry g) (μ.prod volume) := by
  refine tonelli_integrable hg hn hB ?_
  filter_upwards [hsec, hdom] with y hy hle
  rw [← ofReal_integral_eq_lintegral_ofReal hy (Filter.Eventually.of_forall fun x => hn x y)]
  exact ENNReal.ofReal_le_ofReal hle

variable {C J : ℝ}
  (hg : Measurable (Function.uncurry g)) (hn : ∀ x y, 0 ≤ g x y)
  (hsec : ∀ᵐ y, Integrable (fun x => g x y) μ)
  (hdom : ∀ᵐ y, (∫ x, g x y ∂μ) ≤ C * product S F y)
  (hC : 0 ≤ C) (hJ : 0 < J) (hbound : ∀ i, 0 < S.ρ i → (∫ z, scaled S F i z) ≤ J)

include hBL hf hmeas h0 hint hg hn hdom in
theorem expectation_integrable : Integrable (fun y => ∫ x, g x y ∂μ) :=
  expectation_integrable_of_le hg hn
    ((product_integrable S F hBL hf hmeas h0 hint).const_mul C) hdom

include hBL hf hmeas h0 hint hg hn hsec hdom in
theorem joint_integrable : Integrable (Function.uncurry g) (μ.prod volume) :=
  joint_integrable_of_le hg hn ((product_integrable S F hBL hf hmeas h0 hint).const_mul C)
    hsec hdom

include hBL hf hmeas h0 hint hg hn hdom hC hJ hbound in
/-- Integrate the first exponential estimate in the normal variable. -/
theorem integral_expectation_le :
    (∫ y, ∫ x, g x y ∂μ) ≤ C * J ^ k := by
  have hB := (product_integrable S F hBL hf hmeas h0 hint).const_mul C
  have hi := expectation_integrable S F hBL hf hmeas h0 hint hg hn hdom
  refine (integral_mono_ae hi hB hdom).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_product_le S F hBL hf hmeas h0 hint hJ hbound) hC

include hBL hf hmeas h0 hint hg hn hsec hdom hC hJ hbound in
/-- Exchanging the two integrals exposes the normal integral for Gaussian evaluation. -/
theorem expectation_integral_le :
    (∫ x, (∫ y, g x y) ∂μ) ≤ C * J ^ k := by
  rw [integral_integral_swap (joint_integrable S F hBL hf hmeas h0 hint hg hn hsec hdom)]
  exact integral_expectation_le S F hBL hf hmeas h0 hint hg hn hdom hC hJ hbound

include hBL hf hmeas h0 hint hg hn hC hJ hbound in
/-- Tonelli version with no section-integrability input. -/
theorem tonelli_le
    (hdom' : ∀ᵐ y, (∫⁻ x, ENNReal.ofReal (g x y) ∂μ) ≤ ENNReal.ofReal (C * product S F y)) :
    (∫ x, (∫ y, g x y) ∂μ) ≤ C * J ^ k := by
  have hj := tonelli_integrable hg hn
    ((product_integrable S F hBL hf hmeas h0 hint).const_mul C) hdom'
  refine expectation_integral_le S F hBL hf hmeas h0 hint hg hn hj.prod_left_ae ?_
    hC hJ hbound
  filter_upwards [hdom', hj.prod_left_ae] with y hy hi
  change Integrable (fun x => g x y) μ at hi
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => hn x y),
    ENNReal.toReal_ofReal (integral_nonneg fun x => hn x y),
    ENNReal.toReal_ofReal (mul_nonneg hC (product_nonneg S F hf y))] at he
  exact he

include hBL hf hmeas h0 hint hg hn hsec hdom in
/-- If the normal integral evaluates almost surely to D times a function,
that function is integrable for any nonzero D. -/
theorem evaluated_integrable {D : ℝ} {R : Ω → ℝ} (hD : D ≠ 0)
    (heval : ∀ᵐ x ∂μ, (∫ y, g x y) = D * R x) : Integrable R μ := by
  have hj := joint_integrable S F hBL hf hmeas h0 hint hg hn hsec hdom
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hD) R).mp
    (hj.integral_prod_left.congr heval)

include hBL hf hmeas h0 hint hg hn hsec hdom hC hJ hbound in
/-- Substitute the Gaussian integral identity, which is only needed almost surely. -/
theorem evaluated_le {D : ℝ} {R : Ω → ℝ}
    (heval : ∀ᵐ x ∂μ, (∫ y, g x y) = D * R x) :
    D * (∫ x, R x ∂μ) ≤ C * J ^ k := by
  rw [← integral_const_mul, ← integral_congr_ae heval]
  exact expectation_integral_le S F hBL hf hmeas h0 hint hg hn hsec hdom hC hJ hbound

end Tonelli

/-! ### One-dimensional estimate in the case m ≤ 1/2 -/

/-- Average of the exponential of a linear function, including the zero-slope case. -/
theorem integral_exp_line_le {s : ℝ} (hs : 0 ≤ s) :
    (∫ u in (0:ℝ)..1, exp (s * u + -s)) ≤ (1 + s/2)⁻¹ := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  have h : 2 - s ≤ (2 + s) * exp (-s) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos s), mul_comm]
    rcases lt_or_ge s 2 with hlt | hge
    · exact (le_div_iff₀ (sub_pos.mpr hlt)).mp (Real.exp_le_two_add_div_two_sub hs.le hlt)
    · exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr hge)).trans
        (by positivity)
  rw [intervalIntegral.integral_comp_mul_add Real.exp hs.ne' (-s), mul_one, add_neg_cancel,
    mul_zero, zero_add, integral_exp, exp_zero, smul_eq_mul, ← div_eq_inv_mul,
    ← one_div, div_le_div_iff₀ hs (by positivity)]
  linarith

/-- Same scalar function as in the first BL application, written here so this
file and its scalar estimates only need the geometric definitions. -/
def factor (c β t : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, exp (-t^2 * ((1-u^2) * (β-u^2*(1-u^2)/(2*c))) / c)

theorem factor_nonneg (c β t : ℝ) : 0 ≤ factor c β t :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => (exp_pos _).le

theorem factor_measurable (c β : ℝ) : Measurable (factor c β) := by
  apply Continuous.measurable
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t u => exp (-t^2 * ((1-u^2) * (β-u^2*(1-u^2)/(2*c))) / c))
    (by unfold Function.uncurry; fun_prop) 0 1

theorem factor_zero (c β : ℝ) : factor c β 0 = 1 := by simp [factor]

/-- Equation (energy-tail) for any admissible α, including α = 0. -/
theorem factor_tail {c β α : ℝ} (hc : 0 < c) (ha : 0 ≤ α)
    (hβ : α ≤ β - 1/(8*c)) (t : ℝ) :
    factor c β t ≤ (1 + α * t^2 / (2*c))⁻¹ := by
  let s := α * t^2 / c
  rw [show α * t^2 / (2*c) = s/2 by dsimp [s]; ring]
  refine le_trans ?_ (integral_exp_line_le (show 0 ≤ s by unfold s; positivity))
  unfold factor
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  intro u hu
  have hu' : u^2 ≤ u := by nlinarith [hu.1, hu.2]
  have hq : u^2*(1-u^2)/(2*c) ≤ 1/(8*c) := by
    calc
      _ ≤ (1/4)/(2*c) :=
        div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (u^2 - 1/2)]) (by positivity)
      _ = _ := by ring
  have hB : (1-u) * α ≤ (1-u^2) * (β-u^2*(1-u^2)/(2*c)) :=
    mul_le_mul (sub_le_sub_left hu' _) (hβ.trans (sub_le_sub_left hq _)) ha
      (sub_nonneg.mpr (hu'.trans hu.2))
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ -t^2 * ((1-u)*α) / c := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonpos_left hB (neg_nonpos.mpr (sq_nonneg _))) hc.le
    _ = _ := by unfold s; ring

/-- Raising the tail bound to the power c/ρ and applying Bernoulli cancels
ρ, giving a majorant that is uniform in the active column. -/
theorem factor_scaled_le {ρ c β α : ℝ} (hr : 0 < ρ) (hrc : ρ ≤ c) (ha : 0 ≤ α)
    (hβ : α ≤ β - 1/(8*c)) (z : ℝ) :
    factor c β (√ρ * z) ^ (c/ρ) ≤ (1 + α * z^2 / 2)⁻¹ := by
  have hc := hr.trans_le hrc
  have hp : 1 ≤ c/ρ := (one_le_div hr).mpr hrc
  have hx : 0 ≤ α * (√ρ * z)^2 / (2*c) := by positivity
  refine (Real.rpow_le_rpow (factor_nonneg _ _ _) (factor_tail hc ha hβ _)
    (zero_le_one.trans hp)).trans ?_
  rw [Real.inv_rpow (by positivity), inv_le_inv₀ (by positivity) (by positivity)]
  have h := one_add_mul_self_le_rpow_one_add ((by norm_num : (-1:ℝ) ≤ 0).trans hx) hp
  rwa [show c/ρ * (α * (√ρ * z)^2 / (2*c)) = α * z^2 / 2 by
    rw [mul_pow, Real.sq_sqrt hr.le]; field_simp] at h

/-- First choice of parameters, β = 1/2 and α = 1/4. -/
theorem scaled_half_le (hm : S.m ≤ 1/2) (i : Fin N) (hi : 0 < S.ρ i) (z : ℝ) :
    scaled S (fun j => factor (1 - S.ρ j) (1/2)) i z ≤ (1 + ((√8)⁻¹ * z)^2)⁻¹ := by
  have hr := (S.ρ_le_m i).trans hm
  have hc : 0 < 1 - S.ρ i := by linarith
  have hb : (1:ℝ)/4 ≤ 1/2 - 1/(8*(1-S.ρ i)) := by
    rw [le_sub_comm, div_le_iff₀ (by positivity)]
    linarith
  refine (factor_scaled_le hi (by linarith : S.ρ i ≤ 1-S.ρ i)
    (by norm_num) hb z).trans_eq ?_
  rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
  ring_nf

theorem scaled_half_integrable (hm : S.m ≤ 1/2) (i : Fin N) (hi : 0 < S.ρ i) :
    Integrable (scaled S (fun j => factor (1 - S.ρ j) (1/2)) i) := by
  refine (integrable_inv_one_add_mul_sq (by positivity : (√8)⁻¹ ≠ (0:ℝ))).mono'
    (scaled_measurable S _ (fun j => factor_measurable _ _) i).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (scaled_nonneg S _ (fun j => factor_nonneg _ _) i z)]
  exact scaled_half_le S hm i hi z

theorem integral_scaled_half_le (hm : S.m ≤ 1/2) (i : Fin N) (hi : 0 < S.ρ i) :
    (∫ z, scaled S (fun j => factor (1 - S.ρ j) (1/2)) i z) ≤ π * √8 := by
  refine (integral_mono (scaled_half_integrable S hm i hi)
    (integrable_inv_one_add_mul_sq (by positivity : (√8)⁻¹ ≠ (0:ℝ)))
    (scaled_half_le S hm i hi)).trans_eq ?_
  rw [integral_univ_inv_one_add_mul_sq, abs_of_pos (by positivity), div_inv_eq_mul]

include hBL in
theorem integral_product_half_le (hm : S.m ≤ 1/2) :
    (∫ y, product S (fun i => factor (1 - S.ρ i) (1/2)) y) ≤ (π * √8)^k :=
  integral_product_le S _ hBL (fun _ => factor_nonneg _ _) (fun _ => factor_measurable _ _)
    (fun _ => factor_zero _ _) (scaled_half_integrable S hm) (by positivity)
    (integral_scaled_half_le S hm)

include hBL in
theorem product_half_integrable (hm : S.m ≤ 1/2) :
    Integrable (product S (fun i => factor (1 - S.ρ i) (1/2))) :=
  product_integrable S _ hBL (fun _ => factor_nonneg _ _) (fun _ => factor_measurable _ _)
    (fun _ => factor_zero _ _) (scaled_half_integrable S hm)

/-- The same tail estimate with the smaller parameters used in the sharp case. -/
theorem factor_tail_sharp {ρ : ℝ} (hm : ρ ≤ 0.006) (t : ℝ) :
    factor (1-ρ) 0.15 t ≤ (1 + 0.024*t^2/(2*(1-ρ)))⁻¹ := by
  have hc : 0 < 1-ρ := by linarith
  refine factor_tail hc (by norm_num) ?_ t
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  linarith

end CubeSections.SecondBL

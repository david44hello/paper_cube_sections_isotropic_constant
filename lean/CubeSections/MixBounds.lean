-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
public import CubeSections.TangentIntegral

@[expose] public section
noncomputable section
namespace CubeSections.MixBounds

open MeasureTheory Matrix Tangent Cutoff
open scoped Matrix ContDiff

variable {N k : ℕ}

private theorem add_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun z => f z + g z) μ := hf.add hg

/-- Cauchy–Schwarz with an integrable upper bound for the second square.
Only the scalar products need to be measurable. -/
theorem integral_cs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (u v : Ω → Fin k → ℝ) {g : Ω → ℝ}
    (hu : Integrable (fun z => u z ⬝ᵥ u z) μ)
    (hv : Integrable (fun z => u z ⬝ᵥ v z) μ)
    (hg : Integrable g μ) (hle : ∀ᵐ z ∂μ, v z ⬝ᵥ v z ≤ g z) :
    |∫ z, u z ⬝ᵥ v z ∂μ| ≤
      Real.sqrt (∫ z, u z ⬝ᵥ u z ∂μ) * Real.sqrt (∫ z, g z ∂μ) := by
  have hn (w : Fin k → ℝ) : 0 ≤ w ⬝ᵥ w :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h (t : ℝ) : 0 ≤ (∫ z, u z ⬝ᵥ u z ∂μ) * (t*t) +
      (2 * ∫ z, u z ⬝ᵥ v z ∂μ) * t + ∫ z, g z ∂μ := by
    rw [← integral_mul_const, ← integral_const_mul, ← integral_mul_const,
      ← integral_add (hu.mul_const _) ((hv.const_mul _).mul_const _),
      ← integral_add (add_int (hu.mul_const _) ((hv.const_mul _).mul_const _)) hg]
    apply integral_nonneg_of_ae
    filter_upwards [hle] with z hz
    have hp := hn (t • u z + v z)
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm (v z) (u z)] at hp
    dsimp
    linarith only [hp, hz]
  have hd := discrim_le_zero h
  unfold discrim at hd
  rw [← Real.sqrt_mul (integral_nonneg fun z => hn (u z)), ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  linarith only [hd]

variable (S : Section N k)

/-- The coefficients of 2 L₀ / m - I. -/
def q (i : Fin N) : ℝ := 2 * S.ρ i / S.m - 1

theorem q_le (i : Fin N) : |q S i| ≤ 1 := by
  unfold q
  have hp := S.m_pos
  have hl := S.ρ_nonneg i
  have hu : 2 * S.ρ i / S.m ≤ 2 :=
    (div_le_iff₀ hp).mpr (by linarith [S.ρ_le_m i])
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ 2 * S.ρ i / S.m by positivity]

def image (d : Fin N → ℝ) (z : E (N-k)) :=
  Tangent.S S.A (weight (S.X z)) *ᵥ (diagonal d *ᵥ S.X z)

def energy (d : Fin N → ℝ) :=
  ∫ z, image S d z ⬝ᵥ image S d z ∂S.law

def meanU := ∫ z, (U S.A (weight (S.X z))).trace ∂S.law

theorem image_one (z : E (N-k)) :
    image S 1 z = Tangent.S S.A (weight (S.X z)) *ᵥ S.X z := by
  simp [image]

/-- The same energy in the quadratic form used in the Gaussian integral. -/
theorem energy_eq (d : Fin N → ℝ) :
    energy S d = ∫ z, (let w := weight (S.X z)
                        let b := (S.A * W w) *ᵥ (diagonal d *ᵥ S.X z)
                        b ⬝ᵥ (T S.A w *ᵥ b)) ∂S.law := by
  apply integral_congr_ae
  filter_upwards [S.ae_open] with z hz
  exact S_form_eq S.A (weight_nonneg (cube_sq hz)) (diagonal d *ᵥ S.X z)

theorem energy_nonneg (d : Fin N → ℝ) : 0 ≤ energy S d :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

open scoped Matrix.Norms.Operator in
theorem image_integrable {d e : Fin N → ℝ} (hd : ∀ i, |d i| ≤ 1) (he : ∀ i, |e i| ≤ 1) :
    Integrable (fun z => image S d z ⬝ᵥ image S e z) S.law := by
  let f (x : Fin N → ℝ) := (diagonal d *ᵥ x) ⬝ᵥ
    ((W (weight x) * P S.A (weight x) * W (weight x)) *ᵥ (diagonal e *ᵥ x))
  have hc (x : Fin N → ℝ) (h : IsUnit (U S.A (weight x))) : ContinuousAt f x := by
    have hv (b : Fin N → ℝ) : ContDiffAt ℝ ∞ (fun y => diagonal b *ᵥ y) x :=
      smooth_mulVec contDiffAt_const contDiffAt_id
    have hw := smooth_mulVec (((smooth_W x).mul (smooth_P h)).mul (smooth_W x)) (hv e)
    exact (ContDiffAt.sum fun i _ =>
      (contDiffAt_pi.mp (hv d) i).mul (contDiffAt_pi.mp hw i)).continuousAt
  have hm := ae_meas S.measurable_X
    (S.ae_open.mono fun _ h => (open_cube_posDef S.rows h).isUnit) hc
  apply Integrable.of_bound (hm.congr ?_) (N : ℝ)
  · filter_upwards [S.ae_open] with z hz
    have hx := cube_sq hz
    have hw := weight_nonneg hx
    have hu := (open_cube_posDef S.rows hz).isUnit
    have hb (b : Fin N → ℝ) (h : ∀ i, |b i| ≤ 1) :
        (diagonal b *ᵥ S.X z) ⬝ᵥ (W (weight (S.X z)) *ᵥ (diagonal b *ᵥ S.X z)) ≤ N := by
      apply W_form_le_N hw (weight_le_one _)
      intro i
      rw [mulVec_diagonal, mul_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _)
        (by nlinarith [(abs_le.mp (h i)).1, (abs_le.mp (h i)).2])).trans (hx i)
    have hp : (W (weight (S.X z)) * P S.A (weight (S.X z)) * W (weight (S.X z))).PosSemidef := by
      simpa only [B, sub_sub_cancel] using W_sub_B_psd S.A hw
    rw [Real.norm_eq_abs, image, image, S_dot S.A hw]
    exact (mixed_abs_le hp ((quad_le (B_psd hu hw) _).trans (hb d hd))
      ((quad_le (B_psd hu hw) _).trans (hb e he))).trans_eq
      (Real.mul_self_sqrt (Nat.cast_nonneg _))
  · filter_upwards [S.ae_open] with z hz
    exact (S_dot S.A (weight_nonneg (cube_sq hz)) _ _).symm

theorem mixed_abs (hm : S.m < 1/2) :
    |S.mixed| ≤ Real.sqrt (energy S 1) * Real.sqrt S.M := by
  have hi := image_integrable S (d := 1) (e := 1) (by simp) (by simp)
  unfold energy
  simp_rw [image_one] at hi ⊢
  refine integral_cs (fun z => Tangent.S S.A (weight (S.X z)) *ᵥ S.X z)
    (fun z => Tangent.S S.A (weight (S.X z)) *ᵥ first S.A (S.X z)) hi
    (integrable_mixedS S.rows S.measurable_X S.ae_open S.ae_ker (S.M_integrable hm))
    (S.M_integrable hm) ?_
  filter_upwards [S.ae_open] with z hz
  have hw := weight_nonneg (cube_sq hz)
  exact (S_form_le (open_cube_posDef S.rows hz).isUnit hw _).trans
    ((L_W_form S.A _ _).le.trans (zSq_le S.A hw (cube_sq hz)))

theorem coarse_mixed (hm : S.m < 1/2) (h : energy S 1 ≤ 3.6*k) :
    |S.mixed| ≤ Real.sqrt (3.6*k) * Real.sqrt S.M :=
  (mixed_abs S hm).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _))

theorem U_integrable :
    Integrable (fun z => (U S.A (weight (S.X z))).trace) S.law := by
  simp_rw [U_trace]
  apply integrable_finsetSum
  intro i _
  apply Integrable.mul_const
  have hc : Continuous (fun x : Fin N → ℝ => weight x i) := by unfold weight; fun_prop
  apply Integrable.of_bound (hc.measurable.comp S.measurable_X).aestronglyMeasurable 1
  filter_upwards [S.ae_open] with z hz
  change ‖weight (S.X z) i‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg (cube_sq hz) i)]
  exact weight_le_one _ _

def centered (z : E (N-k)) := Tangent.S S.A (weight (S.X z)) *ᵥ
  ((L S.A (weight (S.X z)) - (1.5 : ℝ) • diagonal (rho S.A)) *ᵥ S.X z)

theorem centered_eq (z : E (N-k)) :
    image S 1 z ⬝ᵥ centered S z = mixedS S.A (S.X z) -
      (0.75*S.m) * (image S 1 z ⬝ᵥ image S 1 z + image S 1 z ⬝ᵥ image S (q S) z) := by
  have he : (1.5 : ℝ) • (diagonal (rho S.A) *ᵥ S.X z) =
      (0.75*S.m) • (S.X z + diagonal (q S) *ᵥ S.X z) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, mulVec_diagonal, q]
    change 1.5 * (S.ρ i * S.X z i) = _
    have hm := S.m_pos.ne'
    field_simp
    ring
  rw [centered, sub_mulVec, smul_mulVec, he, mulVec_sub, mulVec_smul, mulVec_add,
    dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul, image_one]
  rfl

def cross := ∫ z, image S 1 z ⬝ᵥ image S (q S) z ∂S.law

theorem cross_abs : |cross S| ≤ Real.sqrt (energy S 1) * Real.sqrt (energy S (q S)) :=
  integral_cs (image S 1) (image S (q S)) (image_integrable S (by simp) (by simp))
    (image_integrable S (by simp) (q_le S)) (image_integrable S (q_le S) (q_le S))
    (Filter.Eventually.of_forall fun _ => le_rfl)

theorem centered_abs (hm : S.m < 1/2) :
    |S.mixed - 0.75*S.m*(energy S 1 + cross S)| ≤
      Real.sqrt (energy S 1) * Real.sqrt (S.m*(S.invTrace-3*k+2.25*meanU S)) := by
  have hi := image_integrable S (d := 1) (e := 1) (by simp) (by simp)
  have hq := image_integrable S (d := 1) (by simp) (q_le S)
  have hz := integrable_mixedS S.rows S.measurable_X S.ae_open S.ae_ker (S.M_integrable hm)
  have ht := S.trace_integrable hm
  have hu := U_integrable S
  have hv : Integrable (fun z => image S 1 z ⬝ᵥ centered S z) S.law := by
    simp_rw [centered_eq]
    exact hz.sub' ((add_int hi hq).const_mul _)
  have h := integral_cs (image S 1) (centered S) hi hv
    ((add_int (ht.sub' (integrable_const (3*(k:ℝ)))) (hu.const_mul 2.25)).const_mul S.m)
  have hb : ∀ᵐ z ∂S.law, centered S z ⬝ᵥ centered S z ≤ S.m *
      ((T S.A (weight (S.X z))).trace - 3*k + 2.25*(U S.A (weight (S.X z))).trace) := by
    filter_upwards [S.ae_open] with z hz'
    have hx := cube_sq hz'
    have hp := centered_S_form_le (open_cube_posDef S.rows hz').isUnit
      (weight_nonneg hx) hx S.ρ_le_m 1.5
    norm_num [centered] at hp ⊢
    exact hp
  specialize h hb
  simp only [centered_eq] at h
  rw [integral_sub hz ((add_int hi hq).const_mul _), integral_const_mul, integral_add hi hq,
    integral_const_mul, integral_add (ht.sub' (integrable_const _)) (hu.const_mul _),
    integral_sub ht (integrable_const _), integral_const, integral_const_mul] at h
  simp only [probReal_univ, one_smul] at h
  unfold Section.mixed energy cross Section.invTrace meanU
  exact h

def a := Real.sqrt (energy S 1 / k)

theorem a_nonneg : 0 ≤ a S := Real.sqrt_nonneg _

theorem a_sq : a S ^ 2 = energy S 1 / k :=
  Real.sq_sqrt (div_nonneg (energy_nonneg S 1) S.k_pos.le)

theorem a_sq_le (h : energy S 1 ≤ 0.30*k) : a S ^ 2 ≤ 0.30 := by
  rw [a_sq]
  exact (div_le_iff₀ S.k_pos).mpr h

theorem sharp_mixed (hm : S.m < 1/2) (hQ : energy S (q S) ≤ 0.30*k) :
    1.5*(a S^2-a S*Real.sqrt 0.30)*S.m*k -
      2*a S*Real.sqrt k*Real.sqrt (S.m*(S.invTrace-3*k+2.25*meanU S)) ≤ 2*S.mixed := by
  have he : a S ^ 2 * k = energy S 1 := by rw [a_sq, div_mul_cancel₀ _ S.k_pos.ne']
  have hs : Real.sqrt (energy S 1) = a S * Real.sqrt k := by
    rw [← he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (a_nonneg S)]
  have hq := (cross_abs S).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQ) (Real.sqrt_nonneg _))
  rw [hs, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 0.30)] at hq
  rw [mul_mul_mul_comm, Real.mul_self_sqrt S.k_pos.le] at hq
  have hc := (abs_le.mp (centered_abs S hm)).1
  rw [hs, ← he] at hc
  linarith only [hc, mul_le_mul_of_nonneg_left (abs_le.mp hq).1 S.m_pos.le]

end CubeSections.MixBounds

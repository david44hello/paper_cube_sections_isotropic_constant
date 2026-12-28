-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeSections.Tangent

@[expose] public section

noncomputable section

namespace CubeSections.Cutoff

open MeasureTheory Matrix Filter Topology
open scoped ContDiff
open CubeSections.Tangent

/-! §3. Removing the log-determinant cutoff on a probability space.
The geometric input for each test is just the vanishing integral of
the ambient divergence of its smooth, cut-off field. -/

variable {k N : ℕ} {A : Matrix (Fin k) (Fin N) ℝ} {x : Fin N → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Fin N → ℝ}
variable {v : (Fin N → ℝ) → Fin N → ℝ} {m : ℝ}

/-- The shift by one puts the transition in [-1,0] before translation by j. -/
def χ (j : ℕ) (t : ℝ) := Real.smoothTransition (t + j + 1)

theorem smooth_χ (j : ℕ) : ContDiff ℝ ∞ (χ j) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).add contDiff_const)

theorem χ_zero (j : ℕ) (t : ℝ) (ht : t ≤ -(j : ℝ) - 1) : χ j t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem χ_nonneg (j : ℕ) (t : ℝ) : 0 ≤ χ j t := Real.smoothTransition.nonneg _
theorem χ_le_one (j : ℕ) (t : ℝ) : χ j t ≤ 1 := Real.smoothTransition.le_one _

theorem χ_mono (t : ℝ) : Monotone (fun j => χ j t) := by
  intro i j hij
  exact Real.smoothTransition.monotone (by gcongr)

theorem deriv_χ_nonneg (j : ℕ) (t : ℝ) : 0 ≤ deriv (χ j) t := by
  have hm : Monotone (χ j) := fun _ _ h => Real.smoothTransition.monotone (by gcongr)
  exact hm.deriv_nonneg

theorem hasDerivAt_χ (j : ℕ) (t : ℝ) : HasDerivAt (χ j) (deriv (χ j) t) t :=
  ((smooth_χ j).differentiable (by simp) t).hasDerivAt

theorem χ_eventually (t : ℝ) :
    ∀ᶠ j in atTop, χ j t = 1 ∧ deriv (χ j) t = 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-t)
  filter_upwards [eventually_ge_atTop n] with j hj
  have ht : -(j : ℝ) < t := by linarith [show (n : ℝ) ≤ j from Nat.cast_le.mpr hj]
  have he : χ j =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [lt_mem_nhds ht] with u hu
    exact Real.smoothTransition.one_of_one_le (by linarith)
  exact ⟨he.eq_of_nhds, he.deriv_eq.trans (deriv_const _ _)⟩

theorem deriv_χ_bounded : ∃ C : ℝ, ∀ j t, |deriv (χ j) t| ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv_one
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, fun j t => ?_⟩
  let u := t + (j : ℝ) + 1
  have hd : deriv (χ j) t = deriv Real.smoothTransition u := by
    have he := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) u).hasDerivAt
    have hh := he.comp t (((hasDerivAt_id' t).add_const (j : ℝ)).add_const 1)
    rw [mul_one] at hh
    exact hh.deriv
  rw [hd]
  rcases lt_or_ge u 0 with hu|hu
  · have he : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hu] with z hz using Real.smoothTransition.zero_of_nonpos hz.le
    rw [he.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _
  rcases le_or_gt u 1 with hu'|hu'
  · exact (Real.norm_eq_abs _ ▸ hC u ⟨hu, hu'⟩ : |deriv Real.smoothTransition u| ≤ C).trans
      (le_max_left _ _)
  have he : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
    filter_upwards [lt_mem_nhds hu'] with z hz using Real.smoothTransition.one_of_one_le hz.le
  rw [he.deriv_eq, deriv_const, abs_zero]
  exact le_max_right _ _

def first (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) := L A (weight x) *ᵥ x
def third (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) := W (weight x) *ᵥ first A x

def FluxZero (μ : Measure Ω) (X : Ω → Fin N → ℝ) (A : Matrix (Fin k) (Fin N) ℝ)
    (v : (Fin N → ℝ) → Fin N → ℝ) : Prop :=
  ∀ j : ℕ, (∫ z, coordDiv (cutField A (χ j) v) (X z) ∂μ) = 0

theorem smooth_first (x : Fin N → ℝ) (h : IsUnit (U A (weight x))) :
    ContDiffAt ℝ ∞ (first A) x := smooth_mulVec (smooth_L h) contDiffAt_id

theorem smooth_third (x : Fin N → ℝ) (h : IsUnit (U A (weight x))) :
    ContDiffAt ℝ ∞ (third A) x := smooth_mulVec (smooth_W x) (smooth_first x h)

/-- Smoothness in the coordinates used for the divergence theorem. -/
theorem smooth_section_cutField {n : ℕ} (Q : Matrix (Fin N) (Fin n) ℝ)
    (hv : ∀ y, IsUnit (U A (weight y)) → ContDiffAt ℝ ∞ v y) (j : ℕ) :
    ContDiff ℝ ∞ (fun u => Qᵀ *ᵥ cutField A (χ j) v (Q *ᵥ u)) :=
  Qᵀ.mulVecLin.toContinuousLinearMap.contDiff.comp
    ((smooth_cutField A (smooth_χ j) (χ_zero j) hv).comp Q.mulVecLin.toContinuousLinearMap.contDiff)

/-- Supply a zero integral in the coordinates of a section frame.
In particular Z may be the coordinate map from Euclidean space. -/
theorem FluxZero.of_section {n : ℕ} {Q : Matrix (Fin N) (Fin n) ℝ} {Z : Ω → Fin n → ℝ}
    (hQ : Q * Qᵀ = 1 - Aᵀ * A) (hZ : ∀ z, Q *ᵥ Z z = X z)
    (hv : ∀ y, IsUnit (U A (weight y)) → ContDiffAt ℝ ∞ v y)
    (hz : ∀ j : ℕ, (∫ z, coordDiv (fun u => Qᵀ *ᵥ cutField A (χ j) v (Q *ᵥ u)) (Z z) ∂μ) = 0) :
    FluxZero μ X A v := by
  intro j
  refine Eq.trans (integral_congr_ae ?_) (hz j)
  filter_upwards with z
  rw [coordDiv_section_cutField hQ (Z z) (smooth_χ j) (χ_zero j) hv, hZ]

theorem cube_sq (hx : ∀ i, |x i| < 1) (i : Fin N) : x i ^ 2 ≤ 1 := by
  nlinarith [hx i, abs_nonneg (x i), sq_abs (x i)]

theorem continuous_coordDiv {F : (Fin N → ℝ) → Fin N → ℝ} (hF : ContDiff ℝ ∞ F) :
    Continuous (coordDiv F) := by
  let tr : ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) →ₗ[ℝ] ℝ :=
    (LinearMap.trace ℝ _).comp (ContinuousLinearMap.coeLM ℝ)
  have he : coordDiv F = tr ∘ fderiv ℝ F :=
    funext fun x => coordDiv_trace ((hF.differentiable (by simp) x).hasFDerivAt)
  rw [he]
  exact tr.continuous_of_finiteDimensional.comp (hF.continuous_fderiv (by simp))

theorem integrable_cutDiv [IsFiniteMeasure μ] (hX : Measurable X)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hv : ∀ y, IsUnit (U A (weight y)) → ContDiffAt ℝ ∞ v y) (j : ℕ) :
    Integrable (fun z => coordDiv (cutField A (χ j) v) (X z)) μ := by
  have hc := continuous_coordDiv (smooth_cutField A (smooth_χ j) (χ_zero j) hv)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := fun _ : Fin N => (-1 : ℝ))
    (b := fun _ => 1)).exists_bound_of_continuousOn hc.continuousOn
  apply Integrable.of_bound (hc.measurable.comp hX).aestronglyMeasurable C
  filter_upwards [hx] with z hz
  exact hC _ ⟨fun i => (abs_le.mp (hz i).le).1, fun i => (abs_le.mp (hz i).le).2⟩

/-- A scalar expression continuous wherever U is invertible is measurable
along X up to a null set. No extension across the singular locus is needed. -/
theorem ae_meas (hX : Measurable X)
    (hu : ∀ᵐ z ∂μ, IsUnit (U A (weight (X z))))
    {f : (Fin N → ℝ) → ℝ} (hf : ∀ y, IsUnit (U A (weight y)) → ContinuousAt f y) :
    AEStronglyMeasurable (fun z => f (X z)) μ := by
  classical
  let s := {y | IsUnit (U A (weight y))}
  have hs : IsOpen s := isOpen_iff_mem_nhds.mpr fun _ h => eventually_unit_U h
  have hc : ContinuousOn f s := fun y hy => (hf y hy).continuousWithinAt
  have hm := (hc.measurable_piecewise (continuous_const (y := (0 : ℝ))).continuousOn
    hs.measurableSet).comp hX
  apply hm.aestronglyMeasurable.congr
  filter_upwards [hu] with z hz
  simp [Set.piecewise, show X z ∈ s from hz]

/-- Monotone convergence with an a priori uniform upper bound. -/
theorem integrable_limit {f : ℕ → Ω → ℝ} {F : Ω → ℝ} {C : ℝ}
    (hf : ∀ j, Integrable (f j) μ) (hn : ∀ j, 0 ≤ᵐ[μ] f j)
    (hm : ∀ᵐ z ∂μ, Monotone fun j => f j z)
    (ht : ∀ᵐ z ∂μ, Tendsto (fun j => f j z) atTop (𝓝 (F z)))
    (hb : ∀ j, (∫ z, f j z ∂μ) ≤ C) : Integrable F μ := by
  have hF : 0 ≤ᵐ[μ] F := by
    filter_upwards [ht, ae_all_iff.mpr hn] with z hz hz'
    exact ge_of_tendsto' hz hz'
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hf j).1) ht, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hF]
  have ht' := lintegral_tendsto_of_tendsto_of_monotone
    (F := fun z => ENNReal.ofReal (F z))
    (fun j => (hf j).aemeasurable.ennreal_ofReal)
    (hm.mono fun _ hz _ _ hij => ENNReal.ofReal_le_ofReal (hz hij))
    (ht.mono fun _ hz => (ENNReal.continuous_ofReal.tendsto _).comp hz)
  refine lt_of_le_of_lt (le_of_tendsto' ht' fun j => ?_) (ENNReal.ofReal_lt_top (r := C))
  rw [← ofReal_integral_eq_lintegral_ofReal (hf j) (hn j)]
  exact ENNReal.ofReal_le_ofReal (hb j)


def logDet (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :=
  Real.log (U A (weight x)).det

/-- Cut off a continuous scalar test. The extra branch at determinant
zero is needed because the logarithm in Lean is total. -/
theorem integrable_cut_mul [IsFiniteMeasure μ] (hA : A * Aᵀ = 1) (hX : Measurable X)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    {g : ℝ → ℝ} {b : ℝ} (hg : Continuous g) (hg0 : ∀ t ≤ b, g t = 0)
    {f : (Fin N → ℝ) → ℝ} (hf : ∀ y, IsUnit (U A (weight y)) → ContinuousAt f y) :
    Integrable (fun z => g (logDet A (X z)) * f (X z)) μ := by
  let F := fun y => if (U A (weight y)).det = 0 then (0 : ℝ) else g (logDet A y) * f y
  have hc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : (U A (weight y)).det = 0
    · have he : |(U A (weight y)).det| < Real.exp b := by simpa [hy] using Real.exp_pos b
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(smooth_det_U A y).continuousAt.abs.eventually_lt continuousAt_const he]
        with u hu
      dsimp [F]
      split
      · rfl
      · rename_i hn
        have hl : logDet A u ≤ b := by
          rw [logDet, ← Real.log_abs, Real.log_le_iff_le_exp (abs_pos.mpr hn)]
          exact hu.le
        rw [hg0 _ hl, zero_mul]
    · have hu := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hy)
      have hl : ContinuousAt (logDet A) y := (smooth_det_U A y).continuousAt.log hy
      refine ((hg.continuousAt.comp hl).mul (hf y hu)).congr ?_
      filter_upwards [eventually_unit_U hu] with u hu'
      simp [F, det_U_ne hu']
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := fun _ : Fin N => (-1 : ℝ))
    (b := fun _ => 1)).exists_bound_of_continuousOn hc.continuousOn
  have hi : Integrable (fun z => F (X z)) μ := by
    apply Integrable.of_bound (hc.measurable.comp hX).aestronglyMeasurable C
    filter_upwards [hx] with z hz
    exact hC _ ⟨fun i => (abs_le.mp (hz i).le).1, fun i => (abs_le.mp (hz i).le).2⟩
  apply hi.congr
  filter_upwards [hx] with z hz
  exact ite_eq_right (det_U_ne (open_cube_posDef hA hz).isUnit)

open scoped Matrix.Norms.Operator in
theorem continuousAt_trace (h : IsUnit (U A (weight x))) :
    ContinuousAt (fun y => (T A (weight y)).trace) x := by
  exact (ContDiffAt.sum fun i _ => smooth_entry (smooth_T h) i i).continuousAt

open scoped Matrix.Norms.Operator in
theorem continuousAt_Mstar (h : IsUnit (U A (weight x))) :
    ContinuousAt (fun y => Mstar A (weight y)) x := by
  have hc : ContDiffAt ℝ ∞ (fun y => Mstar A (weight y)) x := by
    unfold Mstar
    refine ContDiffAt.sum fun i _ => ?_
    exact (contDiffAt_pi.mp (smooth_weight x) i).mul ((smooth_entry (smooth_P h) i i).pow 2)
  exact hc.continuousAt

theorem trace_nonneg (A : Matrix (Fin k) (Fin N) ℝ) (hx : ∀ i, |x i| < 1) :
    0 ≤ (T A (weight x)).trace :=
  (T_psd A (weight_nonneg (cube_sq hx))).trace_nonneg

theorem integrable_cut_trace [IsFiniteMeasure μ] (hA : A * Aᵀ = 1) (hX : Measurable X)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1) (j : ℕ) :
    Integrable (fun z => χ j (logDet A (X z)) * (T A (weight (X z))).trace) μ :=
  integrable_cut_mul hA hX hx (smooth_χ j).continuous (χ_zero j) (fun _ hu => continuousAt_trace hu)

section Trace

variable [IsProbabilityMeasure μ]

/-- The first cutoff estimate before the monotone limit. -/
theorem cut_trace_bound (hA : A * Aᵀ = 1) (hm : ∀ i, rho A i ≤ m)
    (hX : Measurable X) (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hk : ∀ᵐ z ∂μ, A *ᵥ X z = 0)
    (hz : FluxZero μ X A (first A)) (j : ℕ) :
    (2 - 4 * m) * (∫ z, χ j (logDet A (X z)) * (T A (weight (X z))).trace ∂μ) ≤ 3 * k := by
  have hi := (integrable_cut_trace hA hX hx j).const_mul (2 - 4 * m)
  have hd := integrable_cutDiv hX hx (smooth_first (A := A)) j
  have hl : (∫ z, coordDiv (cutField A (χ j) (first A)) (X z) +
      (2 - 4 * m) * (χ j (logDet A (X z)) * (T A (weight (X z))).trace) ∂μ) ≤
      ∫ _ : Ω, 3 * (k : ℝ) ∂μ := by
    apply integral_mono_ae (hd.add hi) (integrable_const _)
    filter_upwards [hx, hk] with z hzx hzk
    simp only [Pi.add_apply, ← mul_assoc]
    exact (first_cut_coercive hA hzk (open_cube_posDef hA hzx).isUnit (cube_sq hzx) hm
      (hasDerivAt_χ j _) (χ_nonneg j _) (deriv_χ_nonneg j _)).trans
      (mul_le_of_le_one_right (by positivity) (χ_le_one _ _))
  rw [integral_add hd hi, hz j, zero_add, integral_const_mul, integral_const] at hl
  simpa using hl

/-- The inverse trace is integrable. In particular this is not an
assumption hidden in a real-valued integral of a singular function. -/
theorem integrable_trace (hA : A * Aᵀ = 1) (hm : ∀ i, rho A i ≤ m) (hm' : m < 1/2)
    (hX : Measurable X) (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hk : ∀ᵐ z ∂μ, A *ᵥ X z = 0) (hz : FluxZero μ X A (first A)) :
    Integrable (fun z => (T A (weight (X z))).trace) μ := by
  have hp : 0 < 2 - 4 * m := by linarith
  refine integrable_limit (C := 3 * k / (2 - 4 * m)) (integrable_cut_trace hA hX hx) ?_ ?_ ?_ ?_
  · intro j
    filter_upwards [hx] with z hzx
    exact mul_nonneg (χ_nonneg _ _) (trace_nonneg A hzx)
  · filter_upwards [hx] with z hzx i j hij
    exact mul_le_mul_of_nonneg_right (χ_mono _ hij) (trace_nonneg A hzx)
  · exact Eventually.of_forall fun z => tendsto_const_nhds.congr' <|
      (χ_eventually (logDet A (X z))).mono fun j hj => by simp only [hj.1, one_mul]
  · intro j
    rw [le_div_iff₀ hp, mul_comm]
    exact cut_trace_bound hA hm hX hx hk hz j

end Trace


theorem integrable_Mstar_of_trace (hA : A * Aᵀ = 1) (hm : ∀ i, rho A i ≤ m)
    (hX : Measurable X) (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (ht : Integrable (fun z => (T A (weight (X z))).trace) μ) :
    Integrable (fun z => Mstar A (weight (X z))) μ := by
  apply (ht.const_mul m).mono' (ae_meas hX
    (hx.mono fun _ h => (open_cube_posDef hA h).isUnit) (fun _ hu => continuousAt_Mstar hu))
  filter_upwards [hx] with z hzx
  rw [Real.norm_eq_abs, abs_of_nonneg (Mstar_nonneg A (weight_nonneg (cube_sq hzx)))]
  exact Mstar_le_cube hA hzx hm

theorem integrable_Mstar [IsProbabilityMeasure μ] (hA : A * Aᵀ = 1)
    (hm : ∀ i, rho A i ≤ m) (hm' : m < 1/2)
    (hX : Measurable X) (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hk : ∀ᵐ z ∂μ, A *ᵥ X z = 0) (hz : FluxZero μ X A (first A)) :
    Integrable (fun z => Mstar A (weight (X z))) μ :=
  integrable_Mstar_of_trace hA hm hX hx (integrable_trace hA hm hm' hX hx hk hz)

/-! The cutoff identity and the dominated limit for arbitrary smooth tests. -/

def cross (A : Matrix (Fin k) (Fin N) ℝ) (v : (Fin N → ℝ) → Fin N → ℝ)
    (x : Fin N → ℝ) := first A x ⬝ᵥ field A v x

theorem continuousAt_cross (h : IsUnit (U A (weight x))) (hv : ContDiffAt ℝ ∞ v x) :
    ContinuousAt (cross A v) x := by
  have hc : ContDiffAt ℝ ∞ (cross A v) x := by
    unfold cross dotProduct
    exact ContDiffAt.sum fun i _ => (contDiffAt_pi.mp (smooth_first x h) i).mul
      (contDiffAt_pi.mp (smooth_field h hv) i)
  exact hc.continuousAt

theorem deriv_χ_zero (j : ℕ) (t : ℝ) (ht : t ≤ -(j : ℝ) - 2) : deriv (χ j) t = 0 := by
  have he : χ j =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [gt_mem_nhds (show t < -(j : ℝ) - 1 by linarith)] with s hs
    exact χ_zero j s hs.le
  exact he.deriv_eq.trans (deriv_const _ _)

theorem cut_div_split (h : IsUnit (U A (weight x))) (hv : ContDiffAt ℝ ∞ v x) (j : ℕ) :
    coordDiv (cutField A (χ j) v) x + 2 * (deriv (χ j) (logDet A x) * cross A v x) =
      χ j (logDet A x) * coordDiv (field A v) x := by
  rw [coordDiv_cutField h (hasDerivAt_χ j _) hv, ← mul_assoc, cross, first, logDet,
    sub_add_cancel]

section Cut

variable [IsFiniteMeasure μ]

theorem integrable_cut_cross (hA : A * Aᵀ = 1) (hX : Measurable X)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hv : ∀ y, IsUnit (U A (weight y)) → ContDiffAt ℝ ∞ v y) (j : ℕ) :
    Integrable (fun z => deriv (χ j) (logDet A (X z)) * cross A v (X z)) μ :=
  integrable_cut_mul hA hX hx ((smooth_χ j).continuous_deriv (by simp)) (deriv_χ_zero j)
    (fun y hu => continuousAt_cross hu (hv y hu))

theorem integrable_cut_div (hA : A * Aᵀ = 1) (hX : Measurable X)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hv : ∀ y, IsUnit (U A (weight y)) → ContDiffAt ℝ ∞ v y) (j : ℕ) :
    Integrable (fun z => χ j (logDet A (X z)) * coordDiv (field A v) (X z)) μ := by
  refine ((integrable_cutDiv hX hx hv j).add
    ((integrable_cut_cross hA hX hx hv j).const_mul 2)).congr ?_
  filter_upwards [hx] with z hzx
  have h := (open_cube_posDef hA hzx).isUnit
  exact cut_div_split h (hv _ h) j

/-- Equation (cut). Both terms are integrable for each fixed cutoff,
even before proving integrability of the inverse trace. -/
theorem integral_cut (hA : A * Aᵀ = 1) (hX : Measurable X)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hv : ∀ y, IsUnit (U A (weight y)) → ContDiffAt ℝ ∞ v y)
    (hz : FluxZero μ X A v) (j : ℕ) :
    (∫ z, χ j (logDet A (X z)) * coordDiv (field A v) (X z) ∂μ) =
      2 * ∫ z, deriv (χ j) (logDet A (X z)) * cross A v (X z) ∂μ := by
  calc
    _ = ∫ z, coordDiv (cutField A (χ j) v) (X z) +
        2 * (deriv (χ j) (logDet A (X z)) * cross A v (X z)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hx] with z hzx
      have h := (open_cube_posDef hA hzx).isUnit
      exact (cut_div_split h (hv _ h) j).symm
    _ = _ := by
      rw [integral_add (integrable_cutDiv hX hx hv j)
        ((integrable_cut_cross hA hX hx hv j).const_mul 2), hz j, zero_add, integral_const_mul]

theorem integrable_div_of_bound (hA : A * Aᵀ = 1) (hX : Measurable X)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hv : ∀ y, IsUnit (U A (weight y)) → ContDiffAt ℝ ∞ v y)
    {g : Ω → ℝ} (hg : Integrable g μ)
    (hb : ∀ᵐ z ∂μ, |coordDiv (field A v) (X z)| ≤ g z) :
    Integrable (fun z => coordDiv (field A v) (X z)) μ := by
  refine hg.mono' (aestronglyMeasurable_of_tendsto_ae atTop
    (fun j => (integrable_cut_div hA hX hx hv j).1) ?_) ?_
  · exact Eventually.of_forall fun z => tendsto_const_nhds.congr' <|
      (χ_eventually (logDet A (X z))).mono fun j hj => by simp only [hj.1, one_mul]
  · simpa only [Real.norm_eq_abs] using hb

omit [IsFiniteMeasure μ] in
theorem integrable_cross_of_bound (hA : A * Aᵀ = 1) (hX : Measurable X)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hv : ∀ y, IsUnit (U A (weight y)) → ContDiffAt ℝ ∞ v y)
    {g : Ω → ℝ} (hg : Integrable g μ)
    (hb : ∀ᵐ z ∂μ, |cross A v (X z)| ≤ g z) :
    Integrable (fun z => cross A v (X z)) μ := by
  apply hg.mono' (ae_meas hX (hx.mono fun _ h => (open_cube_posDef hA h).isUnit)
    (fun y hu => continuousAt_cross hu (hv y hu)))
  simpa only [Real.norm_eq_abs] using hb

end Cut


theorem measurable_logDet (A : Matrix (Fin k) (Fin N) ℝ) : Measurable (logDet A) := by
  have hc : Continuous (fun x => (U A (weight x)).det) :=
    continuous_iff_continuousAt.mpr fun x => (smooth_det_U A x).continuousAt
  exact hc.measurable.log

theorem tendsto_integral_χ {t f : Ω → ℝ} (ht : Measurable t) (hf : Integrable f μ) :
    Tendsto (fun j => ∫ z, χ j (t z) * f z ∂μ) atTop (𝓝 (∫ z, f z ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
    (fun j => (((smooth_χ j).continuous.measurable.comp ht).aestronglyMeasurable.mul hf.1))
    hf.norm ?_ ?_
  · intro j
    exact Eventually.of_forall fun z => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (χ_nonneg j _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ_le_one _ _)
  · exact Eventually.of_forall fun z => tendsto_const_nhds.congr' <|
      (χ_eventually (t z)).mono fun j hj => by simp only [hj.1, one_mul]

theorem tendsto_integral_deriv_χ {t f : Ω → ℝ} (ht : Measurable t) (hf : Integrable f μ) :
    Tendsto (fun j => ∫ z, deriv (χ j) (t z) * f z ∂μ) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := deriv_χ_bounded
  have he : (∫ _ : Ω, (0 : ℝ) ∂μ) = 0 := integral_zero _ _
  rw [← he]
  refine tendsto_integral_of_dominated_convergence (fun z => C * ‖f z‖)
    (fun j => (((smooth_χ j).continuous_deriv (by simp)).measurable.comp ht).aestronglyMeasurable.mul
      hf.1) (hf.norm.const_mul C) ?_ ?_
  · intro j
    exact Eventually.of_forall fun z => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _)
  · exact Eventually.of_forall fun z => tendsto_const_nhds.congr' <|
      (χ_eventually (t z)).mono fun j hj => by simp only [hj.2, zero_mul]

/-- Remove the cutoff for any test with integrable divergence and
integrable contraction against Lx. -/
theorem integral_div_zero [IsFiniteMeasure μ] (hA : A * Aᵀ = 1) (hX : Measurable X)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hv : ∀ y, IsUnit (U A (weight y)) → ContDiffAt ℝ ∞ v y)
    (hz : FluxZero μ X A v)
    (hd : Integrable (fun z => coordDiv (field A v) (X z)) μ)
    (hc : Integrable (fun z => cross A v (X z)) μ) :
    (∫ z, coordDiv (field A v) (X z) ∂μ) = 0 := by
  have ht := (measurable_logDet A).comp hX
  have hl := tendsto_integral_χ ht hd
  have hr := (tendsto_integral_deriv_χ ht hc).const_mul 2
  rw [mul_zero] at hr
  exact tendsto_nhds_unique (hl.congr (integral_cut hA hX hx hv hz)) hr


/-! First field. Its uncut divergence has a finite integral too. -/

def wlSq (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :=
  ∑ i, weight x i ^ 2 * l A (weight x) i ^ 2

def jForm (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :=
  x ⬝ᵥ (J A (weight x) *ᵥ x)

theorem wlSq_le (A : Matrix (Fin k) (Fin N) ℝ) (hx : ∀ i, |x i| < 1) :
    wlSq A x ≤ Mstar A (weight x) := by
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [sq]
  exact mul_le_of_le_one_right (weight_nonneg (cube_sq hx) i) (weight_le_one _ _)

theorem first_eq (hA : A * Aᵀ = 1) (hx : ∀ i, |x i| < 1) (hk : A *ᵥ x = 0) :
    coordDiv (field A (first A)) x = 3 * k - 2 * (T A (weight x)).trace - wlSq A x +
      2 * cross A (first A) x + 2 * jForm A x := by
  have hu := (open_cube_posDef hA hx).isUnit
  unfold first
  rw [coordDiv_first hu]
  exact firstDiv_eq hA hk hu rfl

open scoped Matrix.Norms.Operator in
theorem continuousAt_wlSq (h : IsUnit (U A (weight x))) : ContinuousAt (wlSq A) x := by
  have hc : ContDiffAt ℝ ∞ (wlSq A) x := by
    unfold wlSq
    refine ContDiffAt.sum fun i _ => ?_
    exact ((contDiffAt_pi.mp (smooth_weight x) i).pow 2).mul ((smooth_entry (smooth_P h) i i).pow 2)
  exact hc.continuousAt

theorem integrable_wlSq (hA : A * Aᵀ = 1) (hX : Measurable X)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hM : Integrable (fun z => Mstar A (weight (X z))) μ) :
    Integrable (fun z => wlSq A (X z)) μ := by
  apply hM.mono' (ae_meas hX (hx.mono fun _ h => (open_cube_posDef hA h).isUnit)
    (fun _ hu => continuousAt_wlSq hu))
  filter_upwards [hx] with z hz
  have hn : 0 ≤ wlSq A (X z) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  exact wlSq_le A hz

theorem first_abs_le (hA : A * Aᵀ = 1) (hx : ∀ i, |x i| < 1) (hk : A *ᵥ x = 0) :
    |coordDiv (field A (first A)) x| ≤
      3 * k + 2 * (T A (weight x)).trace + 4 * Mstar A (weight x) := by
  have hu := (open_cube_posDef hA hx).isUnit
  have hw := weight_nonneg (cube_sq hx)
  have hs : (∑ i, weight x i ^ 2 * l A (weight x) i ^ 2) ≤ Mstar A (weight x) := by
    exact wlSq_le A hx
  unfold first
  rw [coordDiv_first hu, abs_le]
  constructor
  · rw [firstDiv_eq hA hk hu rfl]
    linarith only [hs, Mstar_nonneg A hw, Nat.cast_nonneg (α := ℝ) k, first_cut_nonneg hu hw x,
      quad_nonneg (J_psd hu hw) x]
  · linarith only [firstDiv_le hA hk hu rfl (cube_sq hx), trace_nonneg A hx]

theorem integrable_first_div [IsFiniteMeasure μ] (hA : A * Aᵀ = 1)
    (hX : Measurable X) (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hk : ∀ᵐ z ∂μ, A *ᵥ X z = 0)
    (ht : Integrable (fun z => (T A (weight (X z))).trace) μ)
    (hM : Integrable (fun z => Mstar A (weight (X z))) μ) :
    Integrable (fun z => coordDiv (field A (first A)) (X z)) μ := by
  apply integrable_div_of_bound hA hX hx smooth_first
    (((integrable_const (3 * (k : ℝ))).add (ht.const_mul 2)).add (hM.const_mul 4))
  filter_upwards [hx, hk] with z hzx hzk
  exact first_abs_le hA hzx hzk

theorem integrable_first_cross (hA : A * Aᵀ = 1)
    (hX : Measurable X) (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hM : Integrable (fun z => Mstar A (weight (X z))) μ) :
    Integrable (fun z => cross A (first A) (X z)) μ := by
  apply integrable_cross_of_bound hA hX hx smooth_first hM
  filter_upwards [hx] with z hz
  have hw := weight_nonneg (cube_sq hz)
  have hu := (open_cube_posDef hA hz).isUnit
  rw [cross, field, first, abs_of_nonneg (first_cut_nonneg hu hw _)]
  exact (B_form_le A hw _).trans (zSq_le A hw (cube_sq hz))

theorem integral_first_of_integrable [IsFiniteMeasure μ] (hA : A * Aᵀ = 1)
    (hX : Measurable X) (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hk : ∀ᵐ z ∂μ, A *ᵥ X z = 0) (hz : FluxZero μ X A (first A))
    (ht : Integrable (fun z => (T A (weight (X z))).trace) μ)
    (hM : Integrable (fun z => Mstar A (weight (X z))) μ) :
    (∫ z, coordDiv (field A (first A)) (X z) ∂μ) = 0 :=
  integral_div_zero hA hX hx smooth_first hz (integrable_first_div hA hX hx hk ht hM)
    (integrable_first_cross hA hX hx hM)

theorem integral_first [IsProbabilityMeasure μ] (hA : A * Aᵀ = 1)
    (hm : ∀ i, rho A i ≤ m) (hm' : m < 1/2)
    (hX : Measurable X) (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hk : ∀ᵐ z ∂μ, A *ᵥ X z = 0) (hz : FluxZero μ X A (first A)) :
    (∫ z, coordDiv (field A (first A)) (X z) ∂μ) = 0 := by
  have ht := integrable_trace hA hm hm' hX hx hk hz
  exact integral_first_of_integrable hA hX hx hk hz ht (integrable_Mstar_of_trace hA hm hX hx ht)

theorem integrable_jForm [IsFiniteMeasure μ] (hA : A * Aᵀ = 1) (hX : Measurable X)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1) (hk : ∀ᵐ z ∂μ, A *ᵥ X z = 0)
    (ht : Integrable (fun z => (T A (weight (X z))).trace) μ)
    (hM : Integrable (fun z => Mstar A (weight (X z))) μ) :
    Integrable (fun z => jForm A (X z)) μ := by
  have h₁ := ((integrable_const (3 * (k : ℝ))).sub' (ht.const_mul 2)).sub'
    (integrable_wlSq hA hX hx hM)
  have h₂ := h₁.add ((integrable_first_cross hA hX hx hM).const_mul 2)
  apply (((integrable_first_div hA hX hx hk ht hM).sub' h₂).const_mul (1/2)).congr
  filter_upwards [hx, hk] with z hzx hzk
  simp only [first_eq hA hzx hzk, Pi.add_apply]
  ring

/-- Exact expectation of the expanded first divergence. The cross term
here is the nonnegative quadratic form of B on Lx. -/
theorem integral_first_expanded [IsProbabilityMeasure μ] (hA : A * Aᵀ = 1)
    (hm : ∀ i, rho A i ≤ m) (hm' : m < 1/2)
    (hX : Measurable X) (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hk : ∀ᵐ z ∂μ, A *ᵥ X z = 0) (hz : FluxZero μ X A (first A)) :
    3 * k - 2 * (∫ z, (T A (weight (X z))).trace ∂μ) - (∫ z, wlSq A (X z) ∂μ) +
      2 * (∫ z, cross A (first A) (X z) ∂μ) + 2 * (∫ z, jForm A (X z) ∂μ) = 0 := by
  have ht := integrable_trace hA hm hm' hX hx hk hz
  have hM := integrable_Mstar_of_trace hA hm hX hx ht
  have h₁ := (integrable_const (3 * (k : ℝ))).sub' (ht.const_mul 2)
  have hw := integrable_wlSq hA hX hx hM
  have hc := (integrable_first_cross hA hX hx hM).const_mul 2
  have hj := (integrable_jForm hA hX hx hk ht hM).const_mul 2
  have hl : Integrable (fun z => 3 * k - 2 * (T A (weight (X z))).trace -
      wlSq A (X z) + 2 * cross A (first A) (X z)) μ := (h₁.sub' hw).add hc
  have he : (∫ z, 3 * k - 2 * (T A (weight (X z))).trace - wlSq A (X z) +
      2 * cross A (first A) (X z) + 2 * jForm A (X z) ∂μ) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) (integral_first_of_integrable hA hX hx hk hz ht hM)
    filter_upwards [hx, hk] with z hzx hzk
    exact (first_eq hA hzx hzk).symm
  rw [integral_add hl hj, integral_add (h₁.sub' hw) hc, integral_sub h₁ hw,
    integral_sub (integrable_const _) (ht.const_mul 2), integral_const,
    integral_const_mul, integral_const_mul, integral_const_mul] at he
  simpa using he

theorem integral_Mstar_le (hA : A * Aᵀ = 1) (hm : ∀ i, rho A i ≤ m)
    (hX : Measurable X) (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (ht : Integrable (fun z => (T A (weight (X z))).trace) μ) :
    (∫ z, Mstar A (weight (X z)) ∂μ) ≤ m * ∫ z, (T A (weight (X z))).trace ∂μ := by
  rw [← integral_const_mul]
  exact integral_mono_ae (integrable_Mstar_of_trace hA hm hX hx ht) (ht.const_mul m)
    (hx.mono fun _ h => Mstar_le_cube hA h hm)

/-- The first inequality of (inverse), retaining the expectation of M*. -/
theorem inverse [IsProbabilityMeasure μ] (hA : A * Aᵀ = 1)
    (hm : ∀ i, rho A i ≤ m) (hm' : m < 1/2)
    (hX : Measurable X) (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hk : ∀ᵐ z ∂μ, A *ᵥ X z = 0) (hz : FluxZero μ X A (first A)) :
    (∫ z, (T A (weight (X z))).trace ∂μ) ≤
      3/2 * k + 2 * ∫ z, Mstar A (weight (X z)) ∂μ := by
  have ht := integrable_trace hA hm hm' hX hx hk hz
  have hM := integrable_Mstar_of_trace hA hm hX hx ht
  have hd := integrable_first_div hA hX hx hk ht hM
  have he : (∫ z, coordDiv (field A (first A)) (X z) ∂μ) ≤
      ∫ z, 3 * k - 2 * (T A (weight (X z))).trace + 4 * Mstar A (weight (X z)) ∂μ := by
    apply integral_mono_ae hd
      (((integrable_const (3 * (k : ℝ))).sub (ht.const_mul 2)).add (hM.const_mul 4))
    filter_upwards [hx, hk] with z hzx hzk
    have hu := (open_cube_posDef hA hzx).isUnit
    unfold first
    rw [coordDiv_first hu]
    exact firstDiv_le hA hzk hu rfl (cube_sq hzx)
  rw [integral_first_of_integrable hA hX hx hk hz ht hM, integral_add
    ((integrable_const _).sub' (ht.const_mul 2)) (hM.const_mul 4),
    integral_sub (integrable_const _) (ht.const_mul 2), integral_const, integral_const_mul,
    integral_const_mul] at he
  simp at he
  linarith only [he]

/-- The second inequality of (inverse). The case m < 0 forces k = 0. -/
theorem inverse_upper [IsProbabilityMeasure μ] (hA : A * Aᵀ = 1)
    (hm : ∀ i, rho A i ≤ m) (hm' : m < 1/2)
    (hX : Measurable X) (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hk : ∀ᵐ z ∂μ, A *ᵥ X z = 0) (hz : FluxZero μ X A (first A)) :
    3/2 * k + 2 * (∫ z, Mstar A (weight (X z)) ∂μ) ≤ 3/2 * k / (1 - 2 * m) := by
  have ht := integrable_trace hA hm hm' hX hx hk hz
  have hM := integral_Mstar_le hA hm hX hx ht
  rw [le_div_iff₀ (by linarith : 0 < 1 - 2 * m)]
  rcases le_or_gt 0 m with hm0 | hm0
  · linarith only [hM, mul_le_mul_of_nonneg_left (inverse hA hm hm' hX hx hk hz) hm0]
  · have hkn : (k : ℝ) ≤ 0 := by
      rw [← sum_rho hA]
      exact Finset.sum_nonpos fun i _ => (hm i).trans hm0.le
    have htn : 0 ≤ ∫ z, (T A (weight (X z))).trace ∂μ :=
      integral_nonneg_of_ae (hx.mono fun _ h => trace_nonneg A h)
    have hMn := hM.trans (mul_nonpos_of_nonpos_of_nonneg hm0.le htn)
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hkn, hMn])
      (by linarith only [hm'])) (by positivity)

theorem integral_trace_le [IsProbabilityMeasure μ] (hA : A * Aᵀ = 1)
    (hm : ∀ i, rho A i ≤ m) (hm' : m < 1/2)
    (hX : Measurable X) (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hk : ∀ᵐ z ∂μ, A *ᵥ X z = 0) (hz : FluxZero μ X A (first A)) :
    (∫ z, (T A (weight (X z))).trace ∂μ) ≤ 3/2 * k / (1 - 2 * m) :=
  (inverse hA hm hm' hX hx hk hz).trans (inverse_upper hA hm hm' hX hx hk hz)


/-! Second and third fields. These use only the integrability of M*. -/

theorem integrable_second_div [IsFiniteMeasure μ] (hA : A * Aᵀ = 1)
    (hX : Measurable X) (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hk : ∀ᵐ z ∂μ, A *ᵥ X z = 0)
    (hM : Integrable (fun z => Mstar A (weight (X z))) μ) :
    Integrable (fun z => coordDiv (field A id) (X z)) μ := by
  apply integrable_div_of_bound hA hX hx (fun _ _ => contDiffAt_id)
    ((integrable_const (4 * (N : ℝ))).add hM)
  filter_upwards [hx, hk] with z hzx hzk
  exact secondDiv_abs_le hzk (open_cube_posDef hA hzx).isUnit (cube_sq hzx)

theorem integrable_second_cross [IsFiniteMeasure μ] (hA : A * Aᵀ = 1)
    (hX : Measurable X) (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hM : Integrable (fun z => Mstar A (weight (X z))) μ) :
    Integrable (fun z => cross A id (X z)) μ := by
  apply integrable_cross_of_bound hA hX hx (fun _ _ => contDiffAt_id)
    (hM.add (integrable_const (N : ℝ)))
  filter_upwards [hx] with z hz
  refine (second_cut_abs_le (open_cube_posDef hA hz).isUnit rfl (cube_sq hz)).trans ?_
  have hn := Mstar_nonneg A (weight_nonneg (cube_sq hz))
  simp only [Pi.add_apply]
  nlinarith only [Real.sq_sqrt hn, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N), hn,
    Nat.cast_nonneg (α := ℝ) N, sq_nonneg (Real.sqrt (Mstar A (weight (X z))) - Real.sqrt N)]

theorem integral_second [IsFiniteMeasure μ] (hA : A * Aᵀ = 1)
    (hX : Measurable X) (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hk : ∀ᵐ z ∂μ, A *ᵥ X z = 0) (hz : FluxZero μ X A id)
    (hM : Integrable (fun z => Mstar A (weight (X z))) μ) :
    (∫ z, coordDiv (field A id) (X z) ∂μ) = 0 :=
  integral_div_zero hA hX hx (fun _ _ => contDiffAt_id) hz
    (integrable_second_div hA hX hx hk hM) (integrable_second_cross hA hX hx hM)

theorem integrable_third_div [IsFiniteMeasure μ] (hA : A * Aᵀ = 1)
    (hX : Measurable X) (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hk : ∀ᵐ z ∂μ, A *ᵥ X z = 0)
    (hM : Integrable (fun z => Mstar A (weight (X z))) μ) :
    Integrable (fun z => coordDiv (field A (third A)) (X z)) μ := by
  apply integrable_div_of_bound hA hX hx smooth_third
    ((integrable_const (4 * (k : ℝ))).add (hM.const_mul (3/2)))
  filter_upwards [hx, hk] with z hzx hzk
  exact thirdDiv_abs_le hzk (open_cube_posDef hA hzx).isUnit (cube_sq hzx)

theorem integrable_third_cross (hA : A * Aᵀ = 1)
    (hX : Measurable X) (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hM : Integrable (fun z => Mstar A (weight (X z))) μ) :
    Integrable (fun z => cross A (third A) (X z)) μ := by
  apply integrable_cross_of_bound hA hX hx smooth_third hM
  filter_upwards [hx] with z hz
  exact third_cut_abs_le (open_cube_posDef hA hz).isUnit rfl (cube_sq hz)

theorem integral_third [IsFiniteMeasure μ] (hA : A * Aᵀ = 1)
    (hX : Measurable X) (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hk : ∀ᵐ z ∂μ, A *ᵥ X z = 0) (hz : FluxZero μ X A (third A))
    (hM : Integrable (fun z => Mstar A (weight (X z))) μ) :
    (∫ z, coordDiv (field A (third A)) (X z) ∂μ) = 0 :=
  integral_div_zero hA hX hx smooth_third hz
    (integrable_third_div hA hX hx hk hM) (integrable_third_cross hA hX hx hM)

/-- Parameter 3 gives the diagonal term in (inertia-main). Parameter 5
gives the diagonal part of (thirdfield). -/
def diagSum (A : Matrix (Fin k) (Fin N) ℝ) (c : ℝ) (x : Fin N → ℝ) :=
  ∑ i, weight x i * l A (weight x) i * (1 - c * x i ^ 2)

def mixedS (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :=
  (S A (weight x) *ᵥ x) ⬝ᵥ (S A (weight x) *ᵥ first A x)

def Y (A : Matrix (Fin k) (Fin N) ℝ) (x : Fin N → ℝ) :=
  P A (weight x) *ᵥ (W (weight x) *ᵥ first A x)

theorem mixedS_eq (A : Matrix (Fin k) (Fin N) ℝ) (hx : ∀ i, |x i| < 1) :
    mixedS A x = ∑ i, x i * weight x i * Y A x i := by
  rw [mixedS, S_dot A (weight_nonneg (cube_sq hx)), ← mulVec_mulVec, ← mulVec_mulVec]
  unfold dotProduct Y
  exact Finset.sum_congr rfl fun i _ => by rw [W, mulVec_diagonal, mul_assoc]

open scoped Matrix.Norms.Operator in
theorem continuousAt_diagSum (c : ℝ) (h : IsUnit (U A (weight x))) :
    ContinuousAt (diagSum A c) x := by
  have hc : ContDiffAt ℝ ∞ (diagSum A c) x := by
    unfold diagSum
    refine ContDiffAt.sum fun i _ => ?_
    exact ((contDiffAt_pi.mp (smooth_weight x) i).mul (smooth_entry (smooth_P h) i i)).mul
      (contDiffAt_const.sub (contDiffAt_const.mul ((contDiffAt_apply ℝ (fun _ : Fin N => ℝ) i x).pow 2)))
  exact hc.continuousAt

theorem diagSum_abs_le (c : ℝ) (hA : A * Aᵀ = 1) (hx : ∀ i, |x i| < 1) :
    |diagSum A c x| ≤ (1 + |c|) * k := by
  have hw := weight_nonneg (cube_sq hx)
  unfold diagSum
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [← sum_wl (open_cube_posDef hA hx).isUnit, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hl := mul_nonneg (hw i) (l_nonneg A hw i)
  rw [abs_mul, abs_of_nonneg hl, mul_comm (1 + |c|)]
  apply mul_le_mul_of_nonneg_left _ hl
  apply (abs_sub _ _).trans
  rw [abs_one, abs_mul, abs_of_nonneg (sq_nonneg (x i))]
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (cube_sq hx i))

theorem integrable_diagSum [IsFiniteMeasure μ] (hA : A * Aᵀ = 1) (hX : Measurable X)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1) (c : ℝ) :
    Integrable (fun z => diagSum A c (X z)) μ := by
  apply Integrable.of_bound (ae_meas hX (hx.mono fun _ h => (open_cube_posDef hA h).isUnit)
    (fun _ hu => continuousAt_diagSum c hu)) ((1 + |c|) * k)
  filter_upwards [hx] with z hz
  rw [Real.norm_eq_abs]
  exact diagSum_abs_le c hA hz

theorem integrable_dot_self [IsFiniteMeasure μ] (hX : Measurable X)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1) : Integrable (fun z => X z ⬝ᵥ X z) μ := by
  have hc : Continuous (fun x : Fin N → ℝ => x ⬝ᵥ x) := by unfold dotProduct; fun_prop
  apply Integrable.of_bound (hc.measurable.comp hX).aestronglyMeasurable (N : ℝ)
  filter_upwards [hx] with z hz
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ X z ⬝ᵥ X z from
    Finset.sum_nonneg fun i _ => mul_self_nonneg (X z i))]
  simpa only [dotProduct, sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => cube_sq hz i)


theorem second_eq (hA : A * Aᵀ = 1) (hx : ∀ i, |x i| < 1) (hk : A *ᵥ x = 0) :
    coordDiv (field A id) x = (N : ℝ) - 3 * (x ⬝ᵥ x) - diagSum A 3 x - 2 * mixedS A x := by
  rw [coordDiv_second (open_cube_posDef hA hx).isUnit]
  exact fieldDiv_x hk rfl (cube_sq hx)

theorem integrable_mixedS [IsFiniteMeasure μ] (hA : A * Aᵀ = 1) (hX : Measurable X)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1) (hk : ∀ᵐ z ∂μ, A *ᵥ X z = 0)
    (hM : Integrable (fun z => Mstar A (weight (X z))) μ) :
    Integrable (fun z => mixedS A (X z)) μ := by
  have h₁ := (integrable_const (N : ℝ)).sub' ((integrable_dot_self hX hx).const_mul 3)
  have h₂ := h₁.sub' (integrable_diagSum hA hX hx 3)
  apply ((h₂.sub' (integrable_second_div hA hX hx hk hM)).const_mul (1/2)).congr
  filter_upwards [hx, hk] with z hzx hzk
  rw [second_eq hA hzx hzk]
  ring

/-- Equation (inertia-main) with D expanded as N minus three times
the expectation of the squared Euclidean norm. -/
theorem inertia_main_of_integrable [IsProbabilityMeasure μ] (hA : A * Aᵀ = 1) (hX : Measurable X)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1) (hk : ∀ᵐ z ∂μ, A *ᵥ X z = 0)
    (hz : FluxZero μ X A id) (hM : Integrable (fun z => Mstar A (weight (X z))) μ) :
    (N : ℝ) - 3 * (∫ z, X z ⬝ᵥ X z ∂μ) =
      (∫ z, diagSum A 3 (X z) ∂μ) + 2 * ∫ z, mixedS A (X z) ∂μ := by
  have hd := integrable_diagSum hA hX hx 3
  have hs := (integrable_mixedS hA hX hx hk hM).const_mul 2
  have hn := (integrable_dot_self hX hx).const_mul 3
  have hi := (integrable_const (N : ℝ)).sub' hn
  have he : (∫ z, (N : ℝ) - 3 * (X z ⬝ᵥ X z) - diagSum A 3 (X z) - 2 * mixedS A (X z) ∂μ) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) (integral_second hA hX hx hk hz hM)
    filter_upwards [hx, hk] with z hzx hzk
    exact (second_eq hA hzx hzk).symm
  rw [integral_sub (hi.sub' hd) hs, integral_sub hi hd, integral_sub (integrable_const _) hn,
    integral_const_mul, integral_const_mul, integral_const] at he
  simp at he
  linarith only [he]

theorem inertia_main [IsProbabilityMeasure μ] (hA : A * Aᵀ = 1)
    (hm : ∀ i, rho A i ≤ m) (hm' : m < 1/2)
    (hX : Measurable X) (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hk : ∀ᵐ z ∂μ, A *ᵥ X z = 0)
    (hz₁ : FluxZero μ X A (first A)) (hz₂ : FluxZero μ X A id) :
    (N : ℝ) - 3 * (∫ z, X z ⬝ᵥ X z ∂μ) =
      (∫ z, diagSum A 3 (X z) ∂μ) + 2 * ∫ z, mixedS A (X z) ∂μ :=
  inertia_main_of_integrable hA hX hx hk hz₂ (integrable_Mstar hA hm hm' hX hx hk hz₁)

/-- The version with y = P W L x. The two sums are definitionally the
functions diagonal and mixed used by CubeSections.Inertia. -/
theorem inertia_main_sums [IsProbabilityMeasure μ] (hA : A * Aᵀ = 1)
    (hm : ∀ i, rho A i ≤ m) (hm' : m < 1/2)
    (hX : Measurable X) (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hk : ∀ᵐ z ∂μ, A *ᵥ X z = 0)
    (hz₁ : FluxZero μ X A (first A)) (hz₂ : FluxZero μ X A id) :
    (N : ℝ) - 3 * (∫ z, X z ⬝ᵥ X z ∂μ) =
      (∫ z, ∑ i, weight (X z) i * l A (weight (X z)) i * (1 - 3 * X z i ^ 2) ∂μ) +
      2 * ∫ z, ∑ i, X z i * weight (X z) i * Y A (X z) i ∂μ := by
  rw [inertia_main hA hm hm' hX hx hk hz₁ hz₂]
  exact congrArg (fun r => (∫ z, diagSum A 3 (X z) ∂μ) + 2 * r)
    (integral_congr_ae (hx.mono fun _ h => mixedS_eq A h))


theorem third_eq (hA : A * Aᵀ = 1) (hx : ∀ i, |x i| < 1) (hk : A *ᵥ x = 0) :
    coordDiv (field A (third A)) x = diagSum A 5 x + thirdError A (weight x) x := by
  unfold third first
  rw [coordDiv_third (open_cube_posDef hA hx).isUnit]
  exact thirdDiv_eq hk rfl

theorem integrable_thirdError [IsFiniteMeasure μ] (hA : A * Aᵀ = 1) (hX : Measurable X)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1) (hk : ∀ᵐ z ∂μ, A *ᵥ X z = 0)
    (hM : Integrable (fun z => Mstar A (weight (X z))) μ) :
    Integrable (fun z => thirdError A (weight (X z)) (X z)) μ := by
  apply ((integrable_third_div hA hX hx hk hM).sub' (integrable_diagSum hA hX hx 5)).congr
  filter_upwards [hx, hk] with z hzx hzk
  simp only [third_eq hA hzx hzk, add_sub_cancel_left]

/-- Integrated (thirdfield) with the signed error. -/
theorem integral_thirdfield [IsFiniteMeasure μ] (hA : A * Aᵀ = 1) (hX : Measurable X)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1) (hk : ∀ᵐ z ∂μ, A *ᵥ X z = 0)
    (hz : FluxZero μ X A (third A)) (hM : Integrable (fun z => Mstar A (weight (X z))) μ) :
    (∫ z, diagSum A 5 (X z) ∂μ) + (∫ z, thirdError A (weight (X z)) (X z) ∂μ) = 0 := by
  rw [← integral_add (integrable_diagSum hA hX hx 5) (integrable_thirdError hA hX hx hk hM)]
  refine Eq.trans (integral_congr_ae ?_) (integral_third hA hX hx hk hz hM)
  filter_upwards [hx, hk] with z hzx hzk
  exact (third_eq hA hzx hzk).symm

theorem integral_thirdError_le (hA : A * Aᵀ = 1)
    (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1) (hM : Integrable (fun z => Mstar A (weight (X z))) μ) :
    |∫ z, thirdError A (weight (X z)) (X z) ∂μ| ≤ 3/2 * ∫ z, Mstar A (weight (X z)) ∂μ := by
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hM.const_mul (3/2))
  filter_upwards [hx] with z hz
  rw [Real.norm_eq_abs]
  exact thirdError_le (open_cube_posDef hA hz).isUnit rfl (cube_sq hz)

theorem diagSum_rescale (hu : IsUnit (U A (weight x))) :
    diagSum A 3 x - 2/5 * (k : ℝ) = 3/5 * diagSum A 5 x := by
  unfold diagSum
  rw [← sum_wl hu, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem integral_diagSum_rescale [IsProbabilityMeasure μ] (hA : A * Aᵀ = 1)
    (hX : Measurable X) (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1) :
    (∫ z, diagSum A 3 (X z) ∂μ) - 2/5 * (k : ℝ) = 3/5 * ∫ z, diagSum A 5 (X z) ∂μ := by
  have he : (∫ z, diagSum A 3 (X z) - 2/5 * k ∂μ) = ∫ z, 3/5 * diagSum A 5 (X z) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hx] with z hz
    exact diagSum_rescale (open_cube_posDef hA hz).isUnit
  rw [integral_sub (integrable_diagSum hA hX hx 3) (integrable_const _), integral_const,
    integral_const_mul] at he
  simpa using he

theorem inertia_error_of_integrable [IsProbabilityMeasure μ] (hA : A * Aᵀ = 1)
    (hX : Measurable X) (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hk : ∀ᵐ z ∂μ, A *ᵥ X z = 0) (hz : FluxZero μ X A (third A))
    (hM : Integrable (fun z => Mstar A (weight (X z))) μ) :
    |(∫ z, diagSum A 3 (X z) ∂μ) - 2/5 * (k : ℝ)| ≤
      9/10 * ∫ z, Mstar A (weight (X z)) ∂μ := by
  have he := eq_neg_of_add_eq_zero_left (integral_thirdfield hA hX hx hk hz hM)
  rw [integral_diagSum_rescale hA hX hx, he, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 3/5)]
  linarith only [integral_thirdError_le hA hx hM]

/-- Equation (inertia-error). Only the first and third fluxes are needed. -/
theorem inertia_error [IsProbabilityMeasure μ] (hA : A * Aᵀ = 1)
    (hm : ∀ i, rho A i ≤ m) (hm' : m < 1/2)
    (hX : Measurable X) (hx : ∀ᵐ z ∂μ, ∀ i, |X z i| < 1)
    (hk : ∀ᵐ z ∂μ, A *ᵥ X z = 0)
    (hz₁ : FluxZero μ X A (first A)) (hz₃ : FluxZero μ X A (third A)) :
    |(∫ z, diagSum A 3 (X z) ∂μ) - 2/5 * (k : ℝ)| ≤
      9/10 * ∫ z, Mstar A (weight (X z)) ∂μ :=
  inertia_error_of_integrable hA hX hx hk hz₃ (integrable_Mstar hA hm hm' hX hx hk hz₁)

end CubeSections.Cutoff


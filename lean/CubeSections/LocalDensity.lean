-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
public import CubeSections.Slice
public import CubeSections.LocalCLT

@[expose] public section
noncomputable section
namespace CubeSections.LocalDensity

open MeasureTheory Set Filter Real
open scoped Topology ENNReal FourierTransform

variable {q : ℕ} {s : ℝ}

/- The unnormalized product law, in ordinary function coordinates. -/
private abbrev side : Measure ℝ := volume.restrict (Icc (-1) 1)
private abbrev box (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => side)

private theorem cube_toPi (n : ℕ) :
    MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → E n)
      (box n) (volume.restrict (cube n)) := by
  have h := (PiLp.volume_preserving_toLp (Fin n)).restrict_preimage cube_closed.measurableSet
  have he : WithLp.toLp 2 ⁻¹' (cube n) =
      univ.pi (fun _ : Fin n => Icc (-1 : ℝ) 1) := by
    ext y
    simp only [mem_preimage, cube, mem_ofPred_eq, mem_univ_pi, mem_Icc, abs_le]
  rw [he, volume_pi, Measure.restrict_pi_pi] at h
  exact h

private lemma integral_side (t : ℝ) :
    (∫ x, Complex.exp (↑(t*x) * Complex.I) ∂side) = 2 * (sinc t : ℂ) := by
  rw [show side = volume.restrict (Ioc (-1 : ℝ) 1) from restrict_Ioc_eq_restrict_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  by_cases ht : t = 0
  · simp [ht]
    norm_num
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => Complex.exp (↑x * Complex.I)) ht,
    mul_neg, mul_one, integral_exp_mul_I_eq_sinc, Complex.real_smul, Complex.ofReal_inv]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  field_simp

/-- Characteristic integral over the cube before normalization. -/
theorem cube_exp (q : ℕ) (a t : ℝ) :
    (∫ y in cube q, Complex.exp (↑(t*(a*∑ i, y i)) * Complex.I)) =
      (2:ℂ)^q * (sinc (a*t) : ℂ)^q := by
  rw [← (cube_toPi q).integral_comp (MeasurableEquiv.toLp 2 (Fin q → ℝ)).measurableEmbedding]
  have he (y : Fin q → ℝ) :
      Complex.exp (↑(t*(a*∑ i, y i)) * Complex.I) =
        ∏ i, Complex.exp (↑((a*t)*y i) * Complex.I) := by
    rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum,
      ← mul_assoc, mul_comm t a]
  change (∫ y : Fin q → ℝ, Complex.exp (↑(t*(a*∑ i, y i)) * Complex.I) ∂box q) = _
  simp_rw [he]
  rw [integral_fintype_prod_eq_pow (fun x : ℝ => Complex.exp (↑((a*t)*x) * Complex.I)),
    integral_side, Fintype.card_fin, mul_pow]

/- Disintegrate first in a single coordinate. At scale a, fixing the other
coordinates translates the interval [-a,a] by their scaled sum b. -/
private def slab (a b : ℝ) : ℝ → ℝ :=
  (Icc (b-a) (b+a)).indicator (fun _ => 1)

private lemma slab_meas {X : Type*} [MeasurableSpace X] {b x : X → ℝ}
    (hb : Measurable b) (hx : Measurable x) (a : ℝ) :
    Measurable (fun p => slab a (b p) (x p)) := by
  have hm : MeasurableSet {p | x p ∈ Icc (b p - a) (b p + a)} :=
    (measurableSet_le (hb.sub measurable_const) hx).inter
      (measurableSet_le hx (hb.add measurable_const))
  exact measurable_const.indicator hm

private lemma slab_nn (a b x : ℝ) : 0 ≤ slab a b x := by
  exact indicator_nonneg (fun _ _ => zero_le_one) _

private lemma slab_le (a b x : ℝ) : ‖slab a b x‖ ≤ 1 := by
  unfold slab
  by_cases h : x ∈ Icc (b-a) (b+a) <;> simp [h]

private lemma slab_cont {a b x : ℝ} (h₁ : b ≠ x+a) (h₂ : b ≠ x-a) :
    ContinuousAt (slab a b) x := by
  by_cases hx : x ∈ Icc (b-a) (b+a)
  · have hi : x ∈ Ioo (b-a) (b+a) :=
      ⟨lt_of_le_of_ne hx.1 (by intro he; apply h₁; linarith),
        lt_of_le_of_ne hx.2 (by intro he; apply h₂; linarith)⟩
    refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds hi] with z hz
    exact (indicator_of_mem (Ioo_subset_Icc_self hz) (fun _ => (1:ℝ))).symm
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with z hz
    exact (indicator_of_notMem hz (fun _ => (1:ℝ))).symm

private lemma ae_sum_ne {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∀ᵐ y ∂box n, a * ∑ i, y i ≠ t := by
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y => a * ∑ i, y i
      map_add' := by intros; simp [Finset.sum_add_distrib, mul_add]
      map_smul' := by intros; simp [← Finset.mul_sum, mul_left_comm] }
  have hL : Function.Surjective L := by
    intro u
    refine ⟨fun _ => u / (a * n), ?_⟩
    change a * (∑ _ : Fin n, u / (a * n)) = u
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn' : (n:ℝ) ≠ 0 := by positivity
    field_simp
  have h : ∀ᵐ y ∂volume, L y ∈ ({t} : Set ℝ)ᶜ :=
    (ae_comp_linearMap_mem_iff L volume volume hL (measurableSet_singleton t).compl).mpr
      (by simp [ae_iff])
  have he : box n = (volume : Measure (Fin n → ℝ)).restrict
      (univ.pi fun _ => Icc (-1:ℝ) 1) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [he]
  exact ae_restrict_of_ae h

private def raw (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  a⁻¹ * ∫ y, slab a (a * ∑ i, y i) x ∂box n

private lemma raw_nonneg {a : ℝ} (ha : 0 < a) (n : ℕ) (x : ℝ) :
    0 ≤ raw a n x :=
  mul_nonneg (inv_nonneg.mpr ha.le) (integral_nonneg fun _ => slab_nn ..)

private lemma raw_cont {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 < a) :
    Continuous (raw a n) := by
  apply continuous_const.mul
  apply continuous_iff_continuousAt.mpr
  intro x
  refine continuousAt_of_dominated (bound := fun _ => 1) ?_ ?_ (integrable_const _) ?_
  · exact .of_forall fun _ => (slab_meas (by fun_prop) measurable_const a).aestronglyMeasurable
  · exact .of_forall fun _ => .of_forall fun _ => slab_le ..
  · filter_upwards [ae_sum_ne hn ha (x+a), ae_sum_ne hn ha (x-a)] with y h₁ h₂
    exact slab_cont h₁ h₂

private lemma integrable_slab (n : ℕ) (a : ℝ) :
    Integrable (fun p : (Fin n → ℝ) × ℝ => slab a (a * ∑ i, p.1 i) p.2)
      ((box n).prod volume) := by
  refine (integrable_prod_iff (slab_meas (by fun_prop) measurable_snd a).aestronglyMeasurable).mpr
    ⟨.of_forall fun y => ?_, ?_⟩
  · change Integrable (slab a (a * ∑ i, y i))
    unfold slab
    apply (integrable_indicator_iff measurableSet_Icc).mpr
    exact integrableOn_const isCompact_Icc.measure_lt_top.ne
  · have he (b : ℝ) : (∫ x, ‖slab a b x‖) = max (2*a) 0 := by
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (slab_nn ..)]
      unfold slab
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Icc, show b+a-(b-a) = 2*a by ring]
    simp_rw [he]
    exact integrable_const _

private lemma raw_integrable (a : ℝ) (n : ℕ) : Integrable (raw a n) :=
  (integrable_slab n a).integral_prod_right.const_mul _

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [CompleteSpace G] in
private lemma side_slab {a : ℝ} (ha : 0 < a) (b : ℝ) (F : ℝ → G) :
    (∫ t, F (a*t+b) ∂side) = a⁻¹ • ∫ x, slab a b x • F x := by
  have he : (fun x => slab a b x • F x) = (Icc (b-a) (b+a)).indicator F := by
    funext x
    by_cases hx : x ∈ Icc (b-a) (b+a) <;> simp [slab, hx]
  rw [he, integral_indicator measurableSet_Icc, ← restrict_Ioc_eq_restrict_Icc,
    show side = volume.restrict (Ioc (-1 : ℝ) 1) from restrict_Ioc_eq_restrict_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_comp_mul_add F ha.ne',
    show a * -1 + b = b - a by ring, show a * 1 + b = b + a by ring,
    intervalIntegral.integral_of_le (by linarith : b-a ≤ b+a)]

private lemma integral_raw (n : ℕ) {a : ℝ} (ha : 0 < a) {F : ℝ → G}
    (hF : StronglyMeasurable F) {C : ℝ} (hb : ∀ x, ‖F x‖ ≤ C) :
    (∫ y in cube (n+1), F (a * ∑ i, y i)) = ∫ x, raw a n x • F x := by
  let B := fun y : Fin n → ℝ => a * ∑ i, y i
  have hB : Measurable B := by unfold B; fun_prop
  have hi : Integrable (fun p : ℝ × (Fin n → ℝ) => F (a*p.1 + B p.2))
      (side.prod (box n)) :=
    .of_bound (hF.comp_measurable (by fun_prop)).aestronglyMeasurable C
      (.of_forall fun _ => hb _)
  have hj : Integrable (Function.uncurry fun (y : Fin n → ℝ) (x : ℝ) =>
      slab a (B y) x • F x) ((box n).prod volume) :=
    (integrable_slab n a).smul_bdd C (hF.comp_measurable measurable_snd).aestronglyMeasurable
      (.of_forall fun _ => hb _)
  calc
    _ = ∫ p : ℝ × (Fin n → ℝ), F (a*p.1 + B p.2) ∂(side.prod (box n)) := by
      rw [← (cube_toPi (n+1)).integral_comp
        (MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)).measurableEmbedding]
      change (∫ y : Fin (n+1) → ℝ, F (a * ∑ i, y i) ∂box (n+1)) = _
      rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => side) 0).symm).integral_comp']
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.sum_univ_succ,
        Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ, Fin.zero_succAbove, cast_eq,
        Fin.cons_zero, mul_add, B]
    _ = ∫ y, ∫ t, F (a*t+B y) ∂side ∂box n := integral_prod_symm _ hi
    _ = a⁻¹ • ∫ y, ∫ x, slab a (B y) x • F x ∂volume ∂box n := by
      simp_rw [side_slab ha, integral_smul]
    _ = _ := by
      rw [integral_integral_swap hj, ← integral_smul]
      apply integral_congr_ae
      filter_upwards with x
      rw [integral_smul_const, smul_smul]
      rfl

/-- Inversion in angular frequency when the Fourier transform is real.
The factor 2π converts Mathlib's frequency variable to the paper's. -/
theorem cosine_inversion {f φ : ℝ → ℝ} (hc : Continuous f) (hf : Integrable f)
    (hφ : Integrable φ)
    (htrans : 𝓕 (fun x => (f x : ℂ)) = fun w => (φ (2*π*w) : ℂ)) (x : ℝ) :
    f x = (∫ t, cos (t*x) * φ t) / (2*π) := by
  have hscaled : Integrable (fun w : ℝ => φ (2*π*w)) :=
    hφ.comp_mul_left' (by positivity)
  have hfourier : Integrable (𝓕 (fun x => (f x : ℂ))) := by
    rw [htrans]
    exact hscaled.ofReal
  have hc' : Continuous (fun x => (f x : ℂ)) := hc.ofReal
  have hi : 𝓕⁻ (𝓕 (fun x => (f x : ℂ))) x = (f x : ℂ) :=
    hf.ofReal.fourierInv_fourier_eq hfourier hc'.continuousAt
  rw [htrans, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hi
  let H := fun w : ℝ => Complex.exp (↑(-2*π*w*(-x)) * Complex.I) * (φ (2*π*w) : ℂ)
  have hint : Integrable H := by
    refine (hscaled.ofReal (𝕜 := ℂ)).bdd_mul (c := 1) (by fun_prop) ?_
    filter_upwards with w
    exact (Complex.norm_exp_ofReal_mul_I _).le
  calc
    _ = RCLike.re (∫ w, H w) := by
      change (∫ w, H w) = (f x : ℂ) at hi
      rw [hi]
      rfl
    _ = ∫ w : ℝ, cos ((2*π*w)*x) * φ (2*π*w) := by
      rw [← integral_re hint]
      apply integral_congr_ae
      filter_upwards with w
      change (H w).re = _
      simp [H, Complex.mul_re, Complex.exp_re]
    _ = _ := by
      rw [Measure.integral_comp_mul_left (fun t => cos (t*x) * φ t) (2*π),
        abs_of_pos (by positivity), smul_eq_mul, div_eq_inv_mul]

private lemma raw_fourier (n : ℕ) {a : ℝ} (ha : 0 < a) :
    𝓕 (fun x => (raw a n x : ℂ)) =
      fun w => ↑((2:ℝ)^(n+1) * sinc (a*(2*π*w))^(n+1)) := by
  funext w
  let t := -(2*π*w)
  have h := integral_raw n ha (F := fun x => Complex.exp (↑(t*x) * Complex.I))
    (by fun_prop) (C := 1) (fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  rw [cube_exp] at h
  rw [Real.fourier_real_eq_integral_exp_smul]
  calc
    _ = ∫ x, raw a n x • Complex.exp (↑(t*x) * Complex.I) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [show -2*π*x*w = t*x by unfold t; ring, smul_eq_mul, Complex.real_smul, mul_comm]
    _ = _ := by
      rw [← h]
      simp [t]

private theorem raw_eq {n : ℕ} (hs : 0 < s) (hq : 4 ≤ n+1) (x : ℝ) :
    raw (√(3*s/(n+1:ℕ))) n x = (2:ℝ)^(n+1) * LocalCLT.d s (n+1) x := by
  have ha : 0 < √(3*s/(n+1:ℕ)) := by positivity
  rw [cosine_inversion (raw_cont (by omega) ha) (raw_integrable _ _)
    ((LocalCLT.integrable_sinc_pow hs hq).const_mul ((2:ℝ)^(n+1))) (raw_fourier n ha)]
  unfold LocalCLT.d
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  exact mul_left_comm ..

private lemma d_eq {n : ℕ} (hs : 0 < s) (hq : 4 ≤ n+1) :
    LocalCLT.d s (n+1) =
      fun x => raw (√(3*s/(n+1:ℕ))) n x / (2:ℝ)^(n+1) := by
  funext x
  rw [raw_eq hs hq, mul_div_cancel_left₀ _ (by positivity)]

theorem continuous_d (hs : 0 < s) (hq : 4 ≤ q) : Continuous (LocalCLT.d s q) := by
  cases q with
  | zero => omega
  | succ n =>
    rw [d_eq hs hq]
    exact (raw_cont (by omega : 0 < n) (by positivity)).div_const _

theorem d_nonneg (hs : 0 < s) (hq : 4 ≤ q) (x : ℝ) : 0 ≤ LocalCLT.d s q x := by
  cases q with
  | zero => omega
  | succ n =>
    rw [d_eq hs hq]
    exact div_nonneg (raw_nonneg (by positivity) _ _) (by positivity)

theorem integrable_d (hs : 0 < s) (hq : 4 ≤ q) : Integrable (LocalCLT.d s q) := by
  cases q with
  | zero => omega
  | succ n =>
    rw [d_eq hs hq]
    exact (raw_integrable _ _).div_const _

private lemma integral_cube_bdd (hs : 0 < s) (hq : 4 ≤ q) {F : ℝ → G}
    (hF : StronglyMeasurable F) {C : ℝ} (hb : ∀ x, ‖F x‖ ≤ C) :
    (∫ y in cube q, F (√(3*s/q) * ∑ i, y i)) =
      (2:ℝ)^q • ∫ x, LocalCLT.d s q x • F x := by
  cases q with
  | zero => omega
  | succ n =>
    rw [integral_raw n (by positivity) hF hb, ← integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    rw [raw_eq hs hq, smul_smul]

/-- Pushforward of ordinary (unnormalized) cube volume. -/
theorem map_cube (hs : 0 < s) (hq : 4 ≤ q) :
    Measure.map (fun y : E q => √(3*s/q) * ∑ i, y i) (volume.restrict (cube q)) =
      (2:ℝ≥0∞)^q • volume.withDensity (fun x => ENNReal.ofReal (LocalCLT.d s q x)) := by
  have : IsFiniteMeasure (volume.restrict (cube q)) :=
    isFiniteMeasure_restrict.mpr cube_compact.measure_lt_top.ne
  have : IsFiniteMeasure (volume.withDensity (fun x => ENNReal.ofReal (LocalCLT.d s q x))) :=
    isFiniteMeasure_withDensity ((hasFiniteIntegral_iff_ofReal
      (.of_forall (d_nonneg hs hq))).mp (integrable_d hs hq).hasFiniteIntegral).ne
  have : IsFiniteMeasure ((2:ℝ≥0∞)^q •
      volume.withDensity (fun x => ENNReal.ofReal (LocalCLT.d s q x))) := by
    constructor
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by finiteness) (measure_lt_top _ _)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map (by fun_prop) F.continuous.aestronglyMeasurable, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul
      (LocalCLT.measurable_d s q).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (d_nonneg hs hq _)]
  exact integral_cube_bdd hs hq F.continuous.stronglyMeasurable F.norm_coe_le_norm

/-- The law of the scaled sum for the uniform probability measure on the cube. -/
theorem map_cube_normalized (hs : 0 < s) (hq : 4 ≤ q) :
    Measure.map (fun y : E q => √(3*s/q) * ∑ i, y i)
        (((2:ℝ≥0∞)^q)⁻¹ • volume.restrict (cube q)) =
      volume.withDensity (fun x => ENNReal.ofReal (LocalCLT.d s q x)) := by
  rw [Measure.map_smul _ (by fun_prop), map_cube hs hq, smul_smul,
    ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_smul]

/-- Matches the definitions of TiltSlice.uniformCube and TiltSlice.rowSum. -/
theorem map_uniformCube (hs : 0 < s) (hq : 4 ≤ q) :
    Measure.map (fun y : E q => √(3*s/q) * ∑ i, y i)
        ((volume (cube q))⁻¹ • volume.restrict (cube q)) =
      volume.withDensity (fun x => ENNReal.ofReal (LocalCLT.d s q x)) := by
  have hv : volume (cube q) = (2:ℝ≥0∞)^q := by
    rw [← ofReal_measureReal cube_compact.measure_lt_top.ne, cube_vol,
      ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [hv]
  exact map_cube_normalized hs hq

/-- The normalized density formula for arbitrary nonnegative measurable tests. -/
theorem lintegral_cube (hs : 0 < s) (hq : 4 ≤ q) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y in cube q, F (√(3*s/q) * ∑ i, y i)) / (2:ℝ≥0∞)^q =
      ∫⁻ x, ENNReal.ofReal (LocalCLT.d s q x) * F x := by
  have h := lintegral_withDensity_eq_lintegral_mul volume
    (LocalCLT.measurable_d s q).ennreal_ofReal hF
  rw [← map_cube_normalized hs hq, lintegral_map hF (by fun_prop), lintegral_smul_measure,
    smul_eq_mul, mul_comm] at h
  rw [div_eq_mul_inv]
  exact h

/-- Normalized integration against real tests, using the Bochner integral convention. -/
theorem integral_cube (hs : 0 < s) (hq : 4 ≤ q) {F : ℝ → ℝ} (hF : Measurable F) :
    (∫ y in cube q, F (√(3*s/q) * ∑ i, y i)) / (2:ℝ)^q =
      ∫ x, LocalCLT.d s q x * F x := by
  have h := integral_withDensity_eq_integral_toReal_smul (μ := volume)
    (LocalCLT.measurable_d s q).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top) F
  rw [← map_cube_normalized hs hq, integral_map (by fun_prop) hF.aestronglyMeasurable,
    integral_smul_measure] at h
  simpa only [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (d_nonneg hs hq _), smul_eq_mul, div_eq_inv_mul] using h

theorem integral_d (hs : 0 < s) (hq : 4 ≤ q) : (∫ x, LocalCLT.d s q x) = 1 := by
  have h := integral_cube hs hq (F := fun _ => 1) measurable_const
  simpa [setIntegral_const, cube_vol] using h.symm

/-- Matches the unfolded interval test in TiltSlice.ScalarDensity. -/
theorem scalarDensity (hs : 0 < s) (hq : 4 ≤ q) (a b : ℝ) :
    (∫ u in cube q, (Icc a b).indicator (fun _ => (1:ℝ)) (√(3*s/q) * ∑ i, u i)) =
      (2:ℝ)^q * ∫ t in Icc a b, LocalCLT.d s q t := by
  have h := integral_cube hs hq (F := (Icc a b).indicator (fun _ => (1:ℝ)))
    (measurable_const.indicator measurableSet_Icc)
  simp_rw [← indicator_mul_right (Icc a b) (LocalCLT.d s q) (fun _ => (1:ℝ)), mul_one,
    integral_indicator measurableSet_Icc] at h
  exact (div_eq_iff (by positivity : (2:ℝ)^q ≠ 0)).mp h |>.trans (mul_comm _ _)

end CubeSections.LocalDensity

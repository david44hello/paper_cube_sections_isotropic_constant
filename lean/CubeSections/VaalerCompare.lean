-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Inputs.Published
public import CubeSections.Unimodal
@[expose] public section
noncomputable section
open Real MeasureTheory
open scoped InnerProductSpace
namespace CubeSections.Vaaler

open Set
open Endpoint (put put_apply put_add put_smul put_cont)
open scoped NNReal ENNReal

variable {N k : ℕ}

private def bell (t : ℝ) := exp (-(π/4) * t^2)

private def window : ℝ → ℝ := (Icc (-1:ℝ) 1).indicator (fun _ => 1)

private lemma integral_bell : (∫ t, bell t) = 2 := by
  unfold bell
  rw [integral_gaussian, show π / (π/4) = 2^2 by field_simp; ring,
    Real.sqrt_sq (by norm_num)]

private lemma integral_window : (∫ t, window t) = 2 := by
  rw [window, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

private lemma int_bell : Integrable bell :=
  Integrable.of_integral_ne_zero (by rw [integral_bell]; norm_num)

private lemma int_window : Integrable window :=
  Integrable.of_integral_ne_zero (by rw [integral_window]; norm_num)

private def factor (I : Finset (Fin N)) (i : Fin N) : ℝ → ℝ :=
  if i ∈ I then bell else window

private def density (I : Finset (Fin N)) (x : E N) := ∏ i, factor I i (x i)

private lemma factor_nonneg (I : Finset (Fin N)) (i : Fin N) (t : ℝ) :
    0 ≤ factor I i t := by
  unfold factor
  split
  · exact (exp_pos _).le
  · exact indicator_nonneg (fun _ _ => zero_le_one) t

private lemma density_nonneg (I : Finset (Fin N)) (x : E N) : 0 ≤ density I x :=
  Finset.prod_nonneg fun i _ => factor_nonneg I i (x i)

private lemma density_even (I : Finset (Fin N)) : Function.Even (density I) := by
  intro x
  refine Finset.prod_congr rfl fun i _ => ?_
  have hw (t : ℝ) : window (-t) = window t := by
    simp only [window, indicator, mem_Icc, ← abs_le, abs_neg]
  by_cases hi : i ∈ I <;> simp [factor, hi, bell, hw]

private lemma density_meas (I : Finset (Fin N)) : Measurable (density I) := by
  have hm (i : Fin N) : Measurable (factor I i) := by
    unfold factor
    split
    · unfold bell
      fun_prop
    · exact measurable_const.indicator measurableSet_Icc
  exact Finset.measurable_prod _ fun i _ => (hm i).comp (by fun_prop)

private lemma integral_factor (I : Finset (Fin N)) (i : Fin N) :
    (∫ t, factor I i t) = 2 := by
  unfold factor
  split
  · exact integral_bell
  · exact integral_window

private lemma int_factor (I : Finset (Fin N)) (i : Fin N) : Integrable (factor I i) :=
  Integrable.of_integral_ne_zero (by rw [integral_factor]; norm_num)

private lemma density_int (I : Finset (Fin N)) : Integrable (density I) := by
  let d (x : Fin N → ℝ) := ∏ i, factor I i (x i)
  have hd : Integrable d := Integrable.fintype_prod (int_factor I)
  exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin N → ℝ)).symm.measurableEmbedding (g := d)).mpr hd

private lemma exp_combo {a b r s u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : r * a + s * b ≤ u) :
    ENNReal.ofReal (exp r) ^ a * ENNReal.ofReal (exp s) ^ b ≤ ENNReal.ofReal (exp u) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (exp_pos _).le ha.le,
    ENNReal.ofReal_rpow_of_nonneg (exp_pos _).le hb.le, ← exp_mul, ← exp_mul,
    ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr h)

private lemma factor_combo (I : Finset (Fin N)) (i : Fin N) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (u v : ℝ) :
    ENNReal.ofReal (factor I i u) ^ a * ENNReal.ofReal (factor I i v) ^ b ≤
      ENNReal.ofReal (factor I i (a*u+b*v)) := by
  unfold factor
  split
  · apply exp_combo ha hb
    have h := sq_norm_combo ha.le hb.le hab u v
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at h
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ π/4 by positivity)]
  · by_cases hu : u ∈ Icc (-1:ℝ) 1
    · by_cases hv : v ∈ Icc (-1:ℝ) 1
      · have hw : a*u+b*v ∈ Icc (-1:ℝ) 1 := convex_Icc _ _ hu hv ha.le hb.le hab
        simp [window, indicator_of_mem hu, indicator_of_mem hv, indicator_of_mem hw]
      · simp [window, indicator_of_notMem hv, ENNReal.zero_rpow_of_pos hb]
    · simp [window, indicator_of_notMem hu, ENNReal.zero_rpow_of_pos ha]

private lemma density_combo (I : Finset (Fin N)) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (x y : E N) :
    ENNReal.ofReal (density I x) ^ a * ENNReal.ofReal (density I y) ^ b ≤
      ENNReal.ofReal (density I (a • x + b • y)) := by
  have he (z : E N) : ENNReal.ofReal (density I z) =
      ∏ i, ENNReal.ofReal (factor I i (z i)) :=
    ENNReal.ofReal_prod_of_nonneg fun i _ => factor_nonneg I i _
  rw [he, he, he, ← ENNReal.prod_rpow_of_nonneg ha.le, ← ENNReal.prod_rpow_of_nonneg hb.le,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod fun i _ => factor_combo I i ha hb hab (x i) (y i)

variable (S : Section N k) {s : ℝ}

/-- Keep the old density in the spare coordinate while evaluating the weight at its new value. -/
private def slice (s : ℝ) (I : Finset (Fin N)) (j : Fin N) (t : ℝ) (x : E N) :=
  density I x * S.weight s (put j x t)

private def marginal (s : ℝ) (I : Finset (Fin N)) (j : Fin N) (t : ℝ) :=
  ∫ x, slice S s I j t x

private lemma slice_nonneg (s : ℝ) (I : Finset (Fin N)) (j : Fin N) (t : ℝ) (x : E N) :
    0 ≤ slice S s I j t x := mul_nonneg (density_nonneg I x) (exp_pos _).le

private lemma weight_le_one (hs : 0 < s) (x : E N) : S.weight s x ≤ 1 :=
  exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by positivity))

private lemma slice_meas (s : ℝ) (I : Finset (Fin N)) (j : Fin N) (t : ℝ) :
    Measurable (slice S s I j t) := by
  have hp : Continuous (fun x : E N => put j x t) :=
    (put_cont j).comp (by fun_prop : Continuous (fun x : E N => (t,x)))
  have hw : Continuous (S.weight s) := Endpoint.weight_cont _ _
  exact (density_meas I).mul (hw.comp hp).measurable

private lemma slice_int (hs : 0 < s) (I : Finset (Fin N)) (j : Fin N) (t : ℝ) :
    Integrable (slice S s I j t) := by
  refine (density_int I).mono' (slice_meas S s I j t).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (slice_nonneg S s I j t x)]
  exact mul_le_of_le_one_right (density_nonneg I x) (weight_le_one S hs _)

private lemma marginal_even (s : ℝ) (I : Finset (Fin N)) (j : Fin N) :
    Function.Even (marginal S s I j) := by
  intro t
  have hp (x : E N) : put j (-x) (-t) = -put j x t := by
    ext i
    by_cases h : i = j <;> simp [h]
  unfold marginal
  rw [← integral_neg_eq_self (slice S s I j (-t))]
  simp only [slice, hp, density_even I _, Section.weight, map_neg, norm_neg]

private lemma slice_combo (hs : 0 < s) (I : Finset (Fin N)) (j : Fin N) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (t u : ℝ) (x y : E N) :
    ENNReal.ofReal (slice S s I j t x) ^ a * ENNReal.ofReal (slice S s I j u y) ^ b ≤
      ENNReal.ofReal (slice S s I j (a*t+b*u) (a • x + b • y)) := by
  have hw : ENNReal.ofReal (S.weight s (put j x t)) ^ a *
      ENNReal.ofReal (S.weight s (put j y u)) ^ b ≤
      ENNReal.ofReal (S.weight s (put j (a • x + b • y) (a*t+b*u))) := by
    unfold Section.weight
    apply exp_combo ha hb
    rw [put_add, put_smul, put_smul, map_add, map_smul, map_smul]
    field_simp
    linarith only [sq_norm_combo ha.le hb.le hab
      (S.A.toEuclideanLin (put j x t)) (S.A.toEuclideanLin (put j y u))]
  simp only [slice, ENNReal.ofReal_mul (density_nonneg I _)]
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le,
    mul_mul_mul_comm]
  exact mul_le_mul (density_combo I ha hb hab x y) hw (by positivity) (by positivity)

private lemma marginal_antitone (hs : 0 < s) (I : Finset (Fin N)) (j : Fin N) :
    AntitoneOn (marginal S s I j) (Ici 0) := by
  intro u hu t _ hut
  rcases hut.eq_or_lt with rfl|h
  · exact le_rfl
  have hu' : 0 ≤ u := hu
  have ht := hu'.trans_lt h
  let a := (t+u)/(2*t)
  let b := (t-u)/(2*t)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := div_pos (sub_pos.mpr h) (by positivity)
  have hab : a+b=1 := by unfold a b; field_simp; ring
  have heq : a*t + b*(-t) = u := by unfold a b; field_simp; ring
  let α : ℝ≥0 := ⟨a,ha.le⟩
  let β : ℝ≥0 := ⟨b,hb.le⟩
  have hp : α + β = 1 := by ext; exact hab
  let F (v : ℝ) (x : E N) := ENNReal.ofReal (slice S s I j v x)
  have hm (v : ℝ) : Measurable (F v) := (slice_meas S s I j v).ennreal_ofReal
  have hf (v : ℝ) : (∫⁻ x, F v x) = ENNReal.ofReal (marginal S s I j v) :=
    (ofReal_integral_eq_lintegral_ofReal (slice_int S hs I j v)
      (Filter.Eventually.of_forall (slice_nonneg S s I j v))).symm
  have hpl := Brunn.prekopaLeindler_space (a := α) (b := β) ha hb hp N
    (F t) (F (-t)) (F (a*t + b*(-t))) (hm t) (hm (-t)) (hm _)
    (slice_combo S hs I j ha hb hab t (-t))
  rw [hf, hf, hf, heq, marginal_even S s I j t, show (α:ℝ) = a by rfl,
    show (β:ℝ) = b by rfl, ← ENNReal.rpow_add_of_nonneg _ _ ha.le hb.le, hab,
    ENNReal.rpow_one] at hpl
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (slice_nonneg S s I j u))).mp hpl

/-- Subtracting the profile at the crossing point costs the same for both densities. -/
private lemma line_compare {f : ℝ → ℝ} (he : Function.Even f) (ha : AntitoneOn f (Ici 0))
    (hb : Integrable (fun t => bell t * f t)) (hw : Integrable (fun t => window t * f t)) :
    (∫ t, bell t * f t) ≤ ∫ t, window t * f t := by
  have hp (t : ℝ) : bell t * f t - bell t * f 1 ≤ window t * f t - window t * f 1 := by
    rw [← mul_sub, ← mul_sub]
    have hft : f |t| = f t := by
      rcases le_total 0 t with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, he t]
    by_cases ht : |t| ≤ 1
    · have hf := ha (show |t| ∈ Ici (0:ℝ) from abs_nonneg t) (mem_Ici.mpr zero_le_one) ht
      rw [hft] at hf
      rw [window, indicator_of_mem (show t ∈ Icc (-1:ℝ) 1 from abs_le.mp ht)]
      exact mul_le_mul_of_nonneg_right
        (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) (sq_nonneg _)))
        (sub_nonneg.mpr hf)
    · have hf := ha (mem_Ici.mpr zero_le_one) (mem_Ici.mpr (abs_nonneg t)) (le_of_not_ge ht)
      rw [hft] at hf
      rw [window, indicator_of_notMem (show t ∉ Icc (-1:ℝ) 1 from fun h => ht (abs_le.mpr h))]
      exact mul_le_mul_of_nonpos_right (exp_pos _).le (sub_nonpos.mpr hf)
  have h := integral_mono (hb.sub (int_bell.mul_const (f 1)))
    (hw.sub (int_window.mul_const (f 1))) hp
  simp only [Pi.sub_apply] at h
  rw [integral_sub hb (int_bell.mul_const _), integral_sub hw (int_window.mul_const _),
    integral_mul_const, integral_mul_const, integral_bell, integral_window] at h
  exact (sub_le_sub_iff_right _).mp h

private lemma density_exchange (I J : Finset (Fin N)) (j : Fin N)
    (he : ∀ i, i ≠ j → factor J i = factor I i) (x : E N) (t : ℝ) :
    factor I j (x j) * density J (put j x t) = factor J j t * density I x := by
  unfold density
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun i => factor I i (x i)) (Finset.mem_univ j),
    put_apply, ite_eq_left rfl, mul_left_comm]
  congr 2
  refine Finset.prod_congr rfl fun i hi => ?_
  have hij := Finset.ne_of_mem_erase hi
  rw [he i hij, put_apply, ite_eq_right hij]

private def mass (s : ℝ) (I : Finset (Fin N)) := ∫ x, density I x * S.weight s x

/-- Swap the auxiliary variable with coordinate j. The unused factor has integral two. -/
private lemma marginal_formula (hs : 0 < s) (I J : Finset (Fin N)) (j : Fin N)
    (he : ∀ i, i ≠ j → factor J i = factor I i) :
    Integrable (fun t => factor J j t * marginal S s I j t) ∧
    (∫ t, factor J j t * marginal S s I j t) = 2 * mass S s J := by
  let G (x : E N) := density J x * S.weight s x
  have hG : Integrable G := by
    have hw : Continuous (S.weight s) := Endpoint.weight_cont _ _
    refine (density_int J).mono' ((density_meas J).mul hw.measurable).aestronglyMeasurable ?_
    filter_upwards with x
    have hn : 0 ≤ G x := mul_nonneg (density_nonneg J x) (exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact mul_le_of_le_one_right (density_nonneg J x) (weight_le_one S hs _)
  let F (p : ℝ × E N) := factor I j p.1 * G p.2
  have hF : Integrable F := (int_factor I j).mul_prod hG
  let H (p : ℝ × E N) := factor J j p.1 * slice S s I j p.1 p.2
  have hh : H = F ∘ Endpoint.exchEquiv j := by
    funext p
    simp only [H, F, G, slice, Function.comp_apply, Endpoint.exchange_apply, ← mul_assoc,
      density_exchange I J j he]
  have hH : Integrable H (volume.prod volume) := by
    rw [hh, ← Measure.volume_eq_prod]
    exact ((Endpoint.exchange_volume j).integrable_comp_emb
      (Endpoint.exchEquiv j).measurableEmbedding (g := F)).mpr hF
  have hv (t : ℝ) : (∫ x, H (t,x)) = factor J j t * marginal S s I j t := by
    simp only [H, marginal, integral_const_mul]
  constructor
  · simpa only [hv] using hH.integral_prod_left
  · simp_rw [← hv]
    rw [← integral_prod H hH, hh, ← Measure.volume_eq_prod]
    change (∫ p, F (Endpoint.exchEquiv j p)) = _
    rw [(Endpoint.exchange_volume j).integral_comp' F, Measure.volume_eq_prod]
    change (∫ p, factor I j p.1 * G p.2 ∂volume.prod volume) = 2 * ∫ x, G x
    rw [integral_prod_mul, integral_factor]

private lemma mass_insert_le (hs : 0 < s) (I : Finset (Fin N)) (j : Fin N) (hj : j ∉ I) :
    mass S s (insert j I) ≤ mass S s I := by
  have hg := marginal_formula S hs I (insert j I) j (fun i hi => by simp [factor, hi])
  have hw := marginal_formula S hs I I j (fun _ _ => rfl)
  rw [show factor (insert j I) j = bell by simp [factor]] at hg
  rw [show factor I j = window by simp [factor, hj]] at hw
  have h := line_compare (marginal_even S s I j) (marginal_antitone S hs I j) hg.1 hw.1
  rw [hg.2, hw.2] at h
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp h

private lemma mass_empty (s : ℝ) : mass S s ∅ = ∫ x in cube N, S.weight s x := by
  rw [mass, ← integral_indicator cube_closed.measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  simp only [density, factor, Finset.notMem_empty, ite_false]
  by_cases hx : x ∈ cube N
  · have h : (∏ i, window (x i)) = 1 :=
      Finset.prod_eq_one fun i _ => indicator_of_mem
        (show x i ∈ Icc (-1:ℝ) 1 from abs_le.mp (hx i)) _
    rw [h, one_mul, indicator_of_mem hx]
  · obtain ⟨i,hi⟩ := not_forall.mp (show ¬∀ i, |x i| ≤ 1 from hx)
    have h : window (x i) = 0 := indicator_of_notMem
      (show x i ∉ Icc (-1:ℝ) 1 from fun ht => hi (abs_le.mpr ht)) _
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h, zero_mul, indicator_of_notMem hx]

private lemma mass_univ (s : ℝ) : mass S s Finset.univ =
    ∫ x : E N, exp (-(π/4) * ‖x‖^2) * S.weight s x := by
  simp only [mass, density, factor, Finset.mem_univ, ite_true, bell, ← Real.exp_sum,
    ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]

/-- Replacing each interval density by the equal-mass Gaussian decreases the weighted mass. -/
theorem mass_compare (S : Section N k) {s : ℝ} (hs : 0 < s) :
    (∫ x : E N, exp (-(π/4) * ‖x‖^2) * S.weight s x) ≤ ∫ x in cube N, S.weight s x := by
  have h (I : Finset (Fin N)) : mass S s I ≤ mass S s ∅ := by
    induction I using Finset.induction_on with
    | empty => exact le_rfl
    | insert j I hj ih => exact (mass_insert_le S hs I j hj).trans ih
  rw [← mass_univ, ← mass_empty]
  exact h Finset.univ

end CubeSections.Vaaler

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
@[expose] public section
noncomputable section
namespace CubeSections.DensityCorollary

open MeasureTheory Set Real Filter
open scoped ContDiff ENNReal Topology

/-! Corollary 6.1. We use Lebesgue measure on the closed interval for a.e.
statements and `mean` (which divides by two) for all scalar pairings. -/

abbrev I := Icc (-1 : ℝ) 1
abbrev ν : Measure ℝ := volume.restrict I

theorem mean_eq (f : ℝ → ℝ) : mean f = (∫ t, f t ∂ν) / 2 := by
  rw [mean, intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]

def pair (f g : ℝ → ℝ) := mean (fun t => f t * g t)
def mon (n : ℕ) (t : ℝ) := t^n
def quad : ℝ → ℝ := 1 - (3 : ℝ) • mon 2
def quartic : ℝ → ℝ := mon 4 - (6/7 : ℝ) • mon 2 + (3/35 : ℝ) • (1 : ℝ → ℝ)

theorem quad_apply (t : ℝ) : quad t = 1 - 3*t^2 := rfl
theorem quartic_apply (t : ℝ) : quartic t = t^4 - 6/7*t^2 + 3/35 := by
  simp [quartic, mon]

variable {f g h : ℝ → ℝ}

private theorem int (hg : Continuous g) : Integrable g ν :=
  hg.continuousOn.integrableOn_compact isCompact_Icc

private theorem int_mul (hf : Integrable f ν) (hg : Continuous g) :
    Integrable (fun t => f t * g t) ν :=
  IntegrableOn.mul_continuousOn hf hg.continuousOn isCompact_Icc

theorem pair_comm (f g : ℝ → ℝ) : pair f g = pair g f := by
  simp only [pair, mul_comm]

theorem pair_one (f : ℝ → ℝ) : pair f 1 = mean f := by simp [pair]

theorem pair_sub (hf : Integrable f ν) (hg : Continuous g) (hh : Continuous h) :
    pair f (g - h) = pair f g - pair f h := by
  simp only [pair, mean_eq, Pi.sub_apply, mul_sub]
  rw [integral_sub (int_mul hf hg) (int_mul hf hh), sub_div]

theorem pair_add (hf : Integrable f ν) (hg : Continuous g) (hh : Continuous h) :
    pair f (g + h) = pair f g + pair f h := by
  simp only [pair, mean_eq, Pi.add_apply, mul_add]
  rw [integral_add (int_mul hf hg) (int_mul hf hh), add_div]

theorem pair_smul (f g : ℝ → ℝ) (c : ℝ) : pair f (c • g) = c * pair f g := by
  simp only [pair, mean_eq, Pi.smul_apply, smul_eq_mul, mul_left_comm (f _ ) c]
  rw [integral_const_mul, mul_div_assoc]

theorem pair_sub_left (hf : Integrable f ν) (hg : Integrable g ν) (hh : ContinuousOn h I) :
    pair (f - g) h = pair f h - pair g h := by
  simp only [pair, mean_eq, Pi.sub_apply, sub_mul]
  rw [integral_sub (IntegrableOn.mul_continuousOn hf hh isCompact_Icc)
    (IntegrableOn.mul_continuousOn hg hh isCompact_Icc), sub_div]

private theorem cm (n : ℕ) : Continuous (mon n) := by unfold mon; fun_prop
private theorem cq : Continuous quad := by unfold quad mon; fun_prop
private theorem cr : Continuous quartic := by unfold quartic mon; fun_prop
private theorem co : Continuous (1 : ℝ → ℝ) := continuous_const

private theorem cs {c : ℝ} (hg : Continuous g) : Continuous (c • g) := by fun_prop

theorem pair_quad (hf : Integrable f ν) :
    pair f quad = pair f 1 - 3 * pair f (mon 2) := by
  rw [quad, pair_sub hf co (cs (cm 2)), pair_smul]

theorem pair_quartic (hf : Integrable f ν) :
    pair f quartic = pair f (mon 4) - 6/7 * pair f (mon 2) + 3/35 * pair f 1 := by
  rw [quartic, pair_add hf ((cm 4).sub (cs (cm 2)))
    (cs co), pair_sub hf (cm 4) (cs (cm 2)),
    pair_smul, pair_smul]

theorem pair_mon (n m : ℕ) :
    pair (mon n) (mon m) =
      ((1:ℝ)^(n+m+1) - (-1:ℝ)^(n+m+1)) / ((n+m:ℕ) + 1 : ℝ) / 2 := by
  simp only [pair, mean, mon, ← pow_add, integral_pow]

theorem pair_one_one : pair 1 1 = 1 := by
  have he : (1 : ℝ → ℝ) = mon 0 := by ext; simp [mon]
  rw [he, pair_mon]
  norm_num

theorem pair_mon_one (n : ℕ) : pair (mon n) 1 = pair (mon n) (mon 0) := by
  simp [pair, mon]

theorem pair_one_quad : pair 1 quad = 0 := by
  rw [pair_quad (int co), pair_one_one, pair_comm 1, pair_mon_one, pair_mon]
  norm_num

theorem pair_two_quad : pair (mon 2) quad = -(4/15) := by
  rw [pair_quad (int (cm 2)), pair_mon_one, pair_mon, pair_mon]
  norm_num

theorem pair_quad_quad : pair quad quad = 4/5 := by
  rw [pair_quad (int cq), pair_comm quad 1, pair_one_quad,
    pair_comm quad (mon 2), pair_two_quad]
  norm_num

theorem pair_one_quartic : pair 1 quartic = 0 := by
  rw [pair_quartic (int co), pair_one_one, pair_comm 1 (mon 4), pair_comm 1 (mon 2),
    pair_mon_one, pair_mon_one, pair_mon, pair_mon]
  norm_num

theorem pair_two_quartic : pair (mon 2) quartic = 0 := by
  rw [pair_quartic (int (cm 2)), pair_mon_one, pair_mon, pair_mon, pair_mon]
  norm_num

/-- Remove the orthogonal projection onto the span of 1 and t². -/
def project (g : ℝ → ℝ) : ℝ → ℝ :=
  g - pair g 1 • (1 : ℝ → ℝ) - (5/4 * pair g quad) • quad

theorem pair_project (hf : Integrable f ν) (hg : Continuous g) :
    pair f (project g) =
      pair f g - pair g 1 * pair f 1 - (5/4 * pair g quad) * pair f quad := by
  rw [project, pair_sub hf (hg.sub (cs co)) (cs cq),
    pair_sub hf hg (cs co), pair_smul, pair_smul]

theorem project_smooth (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (project g) := by
  change ContDiff ℝ ∞ (fun t => g t - pair g 1 * 1 - (5/4 * pair g quad) * quad t)
  simp only [quad_apply]
  fun_prop

theorem project_test (hg : ContDiff ℝ ∞ g) (he : ∀ t, g (-t) = g t) : IsTest (project g) := by
  have hp := project_smooth hg
  have h₀ : pair (project g) 1 = 0 := by
    rw [pair_comm, pair_project (int co) hg.continuous, pair_one_quad, pair_one_one,
      pair_comm 1 g]
    ring
  have hq : pair (project g) quad = 0 := by
    rw [pair_comm, pair_project (int cq) hg.continuous, pair_comm quad 1, pair_one_quad,
      pair_quad_quad, pair_comm quad g]
    ring
  refine ⟨hp.contDiffOn, fun t _ => ?_, (pair_one _).symm.trans h₀, ?_⟩
  · simp [project, quad_apply, he]
  · rw [pair_quad (int hp.continuous), h₀] at hq
    change pair (mon 2) (project g) = 0
    rw [pair_comm]
    linarith

theorem abs_mean_le {B : ℝ} (hf : ∀ t ∈ I, |f t| ≤ B) : |mean f| ≤ B := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -1) (b := 1) (C := B) (f := f) (by
      rw [uIoc_of_le (by norm_num)]
      intro t ht
      rw [Real.norm_eq_abs]
      exact hf t (Ioc_subset_Icc_self ht))
  rw [mean, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  norm_num [Real.norm_eq_abs] at hi
  linarith

theorem abs_quad_le {t : ℝ} (ht : t ∈ I) : |quad t| ≤ 2 := by
  rw [quad_apply, abs_le]
  constructor <;> nlinarith [ht.1, ht.2]

theorem abs_project_le (hb : ∀ t ∈ I, |g t| ≤ 1) {t : ℝ} (ht : t ∈ I) :
    |project g t| ≤ 7 := by
  have h₀ : |pair g 1| ≤ 1 := by rw [pair_one]; exact abs_mean_le hb
  have hq : |pair g quad| ≤ 2 := by
    apply abs_mean_le
    intro x hx
    rw [abs_mul]
    exact (mul_le_mul (hb x hx) (abs_quad_le hx) (abs_nonneg _) zero_le_one).trans
      (by norm_num)
  simp only [project, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 5/4)]
  have ha := (abs_sub (g t) (pair g 1)).trans (add_le_add (hb t ht) h₀)
  nlinarith [mul_le_mul hq (abs_quad_le ht) (abs_nonneg _) (by norm_num)]

theorem size_le {B : ℝ} (hb : 0 ≤ B) (hf : ∀ t ∈ I, |f t| ≤ B) :
    CubeSections.size f ≤ 3 * B := by
  have : Nonempty I := ⟨⟨0, by constructor <;> norm_num⟩⟩
  unfold CubeSections.size
  rw [show 3*B = B + B*2 by ring]
  apply add_le_add
  · apply ciSup_le
    intro t
    have hw : |1 - (t:ℝ)^2| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [t.property.1, t.property.2]
    rw [abs_mul]
    exact (mul_le_mul hw (hf t t.property) (abs_nonneg _) zero_le_one).trans (by simp)
  · apply ciSup_le
    intro b
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_).trans ?_
    · rw [uIoc_of_le b.property.1]
      intro t ht
      rw [Real.norm_eq_abs]
      exact hf t ⟨ht.1.le, ht.2.trans b.property.2⟩
    · exact mul_le_mul_of_nonneg_left (abs_le.mpr (by
        constructor <;> linarith [b.property.1, b.property.2])) hb

theorem size_project_le (hb : ∀ t ∈ I, |g t| ≤ 1) :
    CubeSections.size (project g) ≤ 21 := by
  exact (size_le (by norm_num : (0:ℝ) ≤ 7) (fun _ ht => abs_project_le hb ht)).trans
    (by norm_num)

/-! Smooth duality. First approximate the residual itself in L¹. A smooth
transition from −1 to 1 then has small sign error in the weighted integral. -/

def softSign (d x : ℝ) := 2 * Real.smoothTransition (x / d) - 1

theorem softSign_bound (d x : ℝ) : |softSign d x| ≤ 1 := by
  unfold softSign
  rw [abs_le]
  constructor <;> linarith [smoothTransition.nonneg (x/d), smoothTransition.le_one (x/d)]

theorem softSign_smooth (d : ℝ) : ContDiff ℝ ∞ (softSign d) :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.fun_comp
    (contDiff_id.div_const d))).sub contDiff_const

theorem softSign_error {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    |x| ≤ x * softSign d y + 2 * |x - y| + 2*d := by
  have ha (z : ℝ) : -( |z| ) ≤ z * softSign d y := by
    apply (abs_le.mp (show |z * softSign d y| ≤ |z| from ?_)).1
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (softSign_bound d y) (abs_nonneg z)
  have hy : |y| ≤ y * softSign d y + 2*d := by
    rcases le_or_gt y 0 with h | h
    · rw [abs_of_nonpos h, softSign, smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg h hd.le)]
      linarith
    rcases le_or_gt d y with h' | h'
    · rw [abs_of_pos h, softSign, smoothTransition.one_of_one_le ((one_le_div hd).mpr h')]
      linarith
    · linarith [ha y, abs_of_pos h]
  have hxy := abs_add_le (x-y) y
  rw [sub_add_cancel] at hxy
  linarith [ha (x - y)]

theorem smooth_dual (hf : Integrable f ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, |g t| ≤ 1) ∧
      mean (fun t => |f t|) ≤ pair f g + ε := by
  have hd : 0 < ε / 4 := by positivity
  obtain ⟨u, -, hu, herr⟩ := (memLp_one_iff_integrable.mpr hf).exist_eLpNorm_sub_le
    ENNReal.one_ne_top le_rfl hd
  let g := fun t => softSign (ε/4) (u t)
  have hg : ContDiff ℝ ∞ g := (softSign_smooth _).fun_comp hu
  refine ⟨g, hg, fun _ => softSign_bound _ _, ?_⟩
  have hi := hf.sub (int hu.continuous)
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi, ENNReal.ofReal_le_ofReal_iff hd.le] at herr
  simp only [Pi.sub_apply, Real.norm_eq_abs] at herr
  have hm := int_mul hf hg.continuous
  have he := hi.abs.const_mul 2
  have hc : Integrable (fun _ => 2*(ε/4)) ν := int continuous_const
  have hle := integral_mono hf.abs ((hm.add he).add hc)
    (fun t => softSign_error hd (f t) (u t))
  rw [integral_add' (hm.add he) hc, integral_add' hm he, integral_const_mul,
    integral_const] at hle
  have hmass : ν.real univ = 2 := by
    rw [Measure.real, Measure.restrict_apply_univ, ← Measure.real, Real.volume_real_Icc]
    norm_num
  simp only [hmass, smul_eq_mul, Pi.sub_apply] at hle
  rw [mean_eq, pair, mean_eq]
  linarith

def evenPart (g : ℝ → ℝ) : ℝ → ℝ := (1/2 : ℝ) • (g + fun t => g (-t))

theorem pair_evenPart (hf : Integrable f ν) (he : ∀ᵐ t ∂ν, f (-t) = f t)
    (hg : Continuous g) : pair f (evenPart g) = pair f g := by
  have hr : pair f (fun t => g (-t)) = pair f g := by
    calc
      _ = mean (fun t => f (-t) * g (-t)) := by
        rw [pair, mean_eq, mean_eq]
        congr 1
        exact integral_congr_ae (he.mono fun t ht => by simp only [ht])
      _ = _ := by
        rw [pair, mean, mean, intervalIntegral.integral_comp_neg
          (fun t => f t * g t), neg_neg]
  rw [evenPart, pair_smul, pair_add hf hg (show Continuous (fun t => g (-t)) by fun_prop), hr]
  ring

theorem even_smooth_dual (hf : Integrable f ν) (he : ∀ᵐ t ∂ν, f (-t) = f t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, g (-t) = g t) ∧ (∀ t, |g t| ≤ 1) ∧
      mean (fun t => |f t|) ≤ pair f g + ε := by
  obtain ⟨g, hg, hb, hε'⟩ := smooth_dual hf hε
  refine ⟨evenPart g, ?_, ?_, ?_, ?_⟩
  · change ContDiff ℝ ∞ (fun t => (1/2 : ℝ) * (g t + g (-t)))
    fun_prop
  · intro t
    simp [evenPart, add_comm]
  · intro t
    simp only [evenPart, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (hb t), abs_le.mp (hb (-t))]
  · rwa [pair_evenPart hf he hg.continuous]

/-- The same bound holds for the sum of L¹ norms, with no dimension loss. -/
theorem sum_abs_le {N : ℕ} (r : Fin N → ℝ → ℝ)
    (hr : ∀ i, Integrable (r i) ν) (he : ∀ i, ∀ᵐ t ∂ν, r i (-t) = r i t)
    {B : ℝ} (h : ∀ g : Fin N → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (g i)) →
      (∀ i t, g i (-t) = g i t) → (∀ i t, |g i t| ≤ 1) → (∑ i, pair (r i) (g i)) ≤ B) :
    (∑ i, mean (fun t => |r i t|)) ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hd : 0 < ε / (N + 1 : ℝ) := by positivity
  choose g hg hge hgb herr using fun i => even_smooth_dual (hr i) (he i) hd
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => herr i)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  apply add_le_add (h g hg hge hgb)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (N:ℝ) + 1)]
  linarith

/-! Normalization uses only Geometry. The compactness and positivity arguments
are the ones in Tilt, repeated here to avoid importing the main proof. -/

variable {N k : ℕ} (S : Section N k)

private theorem cube_compact (d : ℕ) : IsCompact (cube d) := by
  have he : cube d = WithLp.toLp 2 '' Icc (fun _ : Fin d => (-1:ℝ)) (fun _ => 1) := by
    ext x
    constructor
    · intro hx
      exact ⟨x.ofLp, ⟨fun i => (abs_le.mp (hx i)).1, fun i => (abs_le.mp (hx i)).2⟩, rfl⟩
    · rintro ⟨x,hx,rfl⟩ i
      exact abs_le.mpr ⟨hx.1 i, hx.2 i⟩
  rw [he]
  exact isCompact_Icc.image
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.continuous_of_finiteDimensional

private theorem mass_pos (s : ℝ) : 0 < ∫ x in cube N, S.weight s x := by
  have hK : cube N ∈ 𝓝 (0 : E N) := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds _ zero_lt_one) ?_
    intro x hx i
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact (show |x i| ≤ ‖x‖ by simpa using PiLp.norm_apply_le x i).trans hx.le
  have : NeZero (volume (cube N)) := ⟨(volume.measure_pos_of_mem_nhds hK).ne'⟩
  have hw : Continuous (S.weight s) := by
    have hA := S.A.toEuclideanLin.continuous_of_finiteDimensional
    unfold Section.weight
    fun_prop
  exact integral_exp_pos (hw.continuousOn.integrableOn_compact (cube_compact N))

theorem tilted_one (s : ℝ) : S.tilted s (fun _ => 1) = 1 := by
  unfold Section.tilted
  split
  · rw [Section.avg, setIntegral_const, smul_eq_mul, mul_one]
    exact div_self S.vol_pos.ne'
  · simp only [mul_one]
    exact div_self (mass_pos S s).ne'

/-- The coordinate defect D_{i,s}. -/
def defect (s : ℝ) (i : Fin N) := 1 - 3 * S.tilted s (fun x => (x i)^2)

def coeff (s : ℝ) (i : Fin N) := 9 * S.ρ i^2 / (8*(1+3*s)^2)

def residual (s : ℝ) (i : Fin N) (f : ℝ → ℝ) : ℝ → ℝ :=
  f - 1 - (5/4 * defect S s i) • quad - coeff S s i • quartic

variable (s : ℝ) (i : Fin N)

theorem residual_apply (f : ℝ → ℝ) (t : ℝ) :
    residual S s i f t =
      f t - 1 - 5/4 * defect S s i * (1 - 3*t^2) -
        9 * S.ρ i^2 / (8*(1+3*s)^2) * (t^4 - 6/7*t^2 + 3/35) := by
  simp only [residual, Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul,
    coeff, quad_apply, quartic_apply]

theorem residual_integrable (hf : Integrable f ν) : Integrable (residual S s i f) ν :=
  ((hf.sub (int co)).sub (int (cs cq))).sub (int (cs cr))

theorem residual_even_ae (he : ∀ᵐ t ∂ν, f (-t) = f t) :
    ∀ᵐ t ∂ν, residual S s i f (-t) = residual S s i f t := by
  filter_upwards [he] with t ht
  simp only [residual_apply, ht]
  ring

theorem residual_pair (hf : Integrable f ν) (hg : ContinuousOn g I) :
    pair (residual S s i f) g = pair f g - pair 1 g -
      5/4 * defect S s i * pair g quad - coeff S s i * pair g quartic := by
  rw [residual, pair_sub_left ((hf.sub (int co)).sub (int (cs cq))) (int (cs cr)) hg,
    pair_sub_left (hf.sub (int co)) (int (cs cq)) hg, pair_sub_left hf (int co) hg,
    pair_comm (_ • quad) g, pair_comm (_ • quartic) g, pair_smul, pair_smul]

variable (hpair : ∀ g : ℝ → ℝ, ContinuousOn g I →
  S.tilted s (fun x => g (x i)) = pair f g)

include hpair in
/-- Continuous-test formula for any representative of the residual. -/
theorem residual_pair_ae {r : ℝ → ℝ} (hr : r =ᵐ[ν] residual S s i f)
    (hf : Integrable f ν) (hg : ContinuousOn g I) :
    pair r g = S.tilted s (fun x => g (x i)) - mean g -
      5/4 * defect S s i * pair g quad - coeff S s i * pair g quartic := by
  have heq : pair r g = pair (residual S s i f) g := by
    rw [pair, pair, mean_eq, mean_eq]
    congr 1
    exact integral_congr_ae (hr.mono fun t ht => by simp only [ht])
  rw [heq, residual_pair S s i hf hg, hpair g hg, pair_comm 1 g, pair_one]

include hpair in
theorem residual_mean_zero (hf : Integrable f ν) :
    pair (residual S s i f) 1 = 0 := by
  rw [residual_pair S s i hf co.continuousOn, ← hpair 1 co.continuousOn, pair_one_one,
    pair_one_quad, pair_one_quartic]
  change S.tilted s (fun _ => 1) - 1 - _ * 0 - _ * 0 = 0
  rw [tilted_one]
  ring

include hpair in
theorem residual_second_zero (hf : Integrable f ν) :
    pair (residual S s i f) (mon 2) = 0 := by
  have h₂ : pair 1 (mon 2) = 1/3 := by
    rw [pair_comm, pair_mon_one, pair_mon]
    norm_num
  rw [residual_pair S s i hf (cm 2).continuousOn, ← hpair _ (cm 2).continuousOn,
    h₂, pair_two_quad, pair_two_quartic, defect]
  unfold mon
  ring

include hpair in
theorem residual_project (hf : Integrable f ν) (hg : Continuous g) :
    pair (residual S s i f) (project g) = pair (residual S s i f) g := by
  have hr := residual_integrable S s i hf
  rw [pair_project hr hg, pair_quad hr, residual_mean_zero S s i hpair hf,
    residual_second_zero S s i hpair hf]
  ring

include hpair in
theorem residual_pair_test (hf : Integrable f ν) (ht : IsTest g) :
    pair (residual S s i f) g = S.tilted s (fun x => g (x i)) -
      9/(8*(1+3*s)^2) * (S.ρ i^2 * mean (fun t => t^4 * g t)) := by
  have h₀ : pair g 1 = 0 := (pair_one _).trans ht.2.2.1
  have h₂ : pair g (mon 2) = 0 := (pair_comm _ _).trans ht.2.2.2
  have h₄ : pair g (mon 4) = mean (fun t => t^4 * g t) := pair_comm _ _
  have hg : Integrable g ν := ht.1.continuousOn.integrableOn_compact isCompact_Icc
  rw [residual_pair S s i hf ht.1.continuousOn, hpair _ ht.1.continuousOn, pair_comm 1 g,
    pair_quad hg, pair_quartic hg, h₀, h₂, h₄, coeff]
  ring

/-- A local form accepts exactly the estimate of `Marginal` at S and s.
Its constant is multiplied by at most 21, independently of N. -/
theorem residual_bound {C : ℝ} (hC : 0 ≤ C) (hs : 0 ≤ s)
    (hmarg : ∀ p : Fin N → ℝ → ℝ, (∀ i, IsTest (p i)) →
      |(∑ i, S.tilted s (fun x => p i (x i))) -
        9/(8*(1+3*s)^2) * ∑ i, S.ρ i^2 * mean (fun u => u^4 * p i u)| ≤
        C * (⨆ i, CubeSections.size (p i)) * S.scale / (1+3*s) ^ (5/2:ℝ))
    (f : Fin N → ℝ → ℝ) (hf : ∀ i, IntegrableOn (f i) I volume)
    (he : ∀ i, ∀ᵐ t ∂ν, f i (-t) = f i t)
    (hpair : ∀ i (g : ℝ → ℝ), ContinuousOn g I →
      S.tilted s (fun x => g (x i)) = pair (f i) g) :
    (∑ i, mean (fun t => |residual S s i (f i) t|)) ≤
      (C*21) * S.scale / (1+3*s) ^ (5/2:ℝ) := by
  refine sum_abs_le (fun i => residual S s i (f i))
    (fun i => residual_integrable S s i (hf i))
    (fun i => residual_even_ae S s i (he i)) ?_
  intro g hg hge hgb
  let p := fun i => project (g i)
  have ht : ∀ i, IsTest (p i) := fun i => project_test (hg i) (hge i)
  have hEq (i : Fin N) :
      pair (residual S s i (f i)) (g i) = S.tilted s (fun x => p i (x i)) -
        9/(8*(1+3*s)^2) * (S.ρ i^2 * mean (fun t => t^4 * p i t)) := by
    rw [← residual_project S s i (hpair i) (hf i) (hg i).continuous]
    exact residual_pair_test S s i (hpair i) (hf i) (ht i)
  simp only [hEq, Finset.sum_sub_distrib, ← Finset.mul_sum]
  refine (le_abs_self _).trans ((hmarg p ht).trans ?_)
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (S.hk.trans S.hdim)
  have hsize : (⨆ i, CubeSections.size (p i)) ≤ 21 :=
    ciSup_le fun i => size_project_le (fun t _ => hgb i t)
  have hscale : 0 ≤ S.scale := mul_nonneg (sqrt_nonneg _) S.δ_pos.le
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize hC) hscale)
    (Real.rpow_nonneg (by positivity) _)

/-- Corollary 6.1 for any versions of the coordinate densities. -/
theorem corollary {m₀ : ℝ} (hmarg : Marginal m₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N k : ℕ} (S : Section N k), S.m ≤ m₀ →
      ∀ s : ℝ, 0 ≤ s → ∀ f : Fin N → ℝ → ℝ,
        (∀ i, IntegrableOn (f i) (Icc (-1 : ℝ) 1) volume) →
        (∀ i, ∀ᵐ t ∂volume.restrict (Icc (-1 : ℝ) 1), f i (-t) = f i t) →
        (∀ i (g : ℝ → ℝ), ContinuousOn g (Icc (-1 : ℝ) 1) →
          S.tilted s (fun x => g (x i)) = pair (f i) g) →
        (∑ i, mean (fun t => |f i t - 1 - 5/4 * defect S s i * (1 - 3*t^2) -
          9 * S.ρ i^2 / (8*(1+3*s)^2) * (t^4 - 6/7*t^2 + 3/35)|)) ≤
          C * S.scale / (1+3*s) ^ (5/2:ℝ) := by
  obtain ⟨C, hC, h⟩ := hmarg
  refine ⟨C*21, by positivity, ?_⟩
  intro N k S hm s hs f hf he hp
  simpa only [residual_apply] using
    residual_bound S s hC hs (fun p ht => h S hm p ht s hs) f hf he hp

/-- Equivalent L¹ estimate when the residual formula holds only almost everywhere. -/
theorem corollary_ae {m₀ : ℝ} (hmarg : Marginal m₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N k : ℕ} (S : Section N k), S.m ≤ m₀ →
      ∀ s : ℝ, 0 ≤ s → ∀ f : Fin N → ℝ → ℝ,
        (∀ i, IntegrableOn (f i) I volume) →
        (∀ i, ∀ᵐ t ∂ν, f i (-t) = f i t) →
        (∀ i (g : ℝ → ℝ), ContinuousOn g I →
          S.tilted s (fun x => g (x i)) = pair (f i) g) →
        ∀ r : Fin N → ℝ → ℝ, (∀ i, r i =ᵐ[ν] residual S s i (f i)) →
        (∑ i, mean (fun t => |r i t|)) ≤ C * S.scale / (1+3*s) ^ (5/2:ℝ) := by
  obtain ⟨C, hC, h⟩ := corollary hmarg
  refine ⟨C, hC, ?_⟩
  intro N k S hm s hs f hf he hp r hr
  refine le_of_eq_of_le (Finset.sum_congr rfl ?_) (h S hm s hs f hf he hp)
  intro i _
  rw [mean_eq, mean_eq]
  congr 1
  exact integral_congr_ae ((hr i).mono fun t ht => by simp only [ht, residual_apply])

end CubeSections.DensityCorollary

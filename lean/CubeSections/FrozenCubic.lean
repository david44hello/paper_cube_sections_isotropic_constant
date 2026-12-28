-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeSections.Geometry
public import CubeSections.Law
public import CubeSections.Projection
public import CubeSections.Cubic

@[expose] public section
noncomputable section

namespace CubeSections.FrozenCubic

open Matrix MeasureTheory Set
open scoped ContDiff ENat
open Primitives (I)
open Projection (eval scalarWeight weightedTest Pstar Rstar Λstar)
open Tangent (weight)

/-! §5, the frozen part of (cubicreplace). The two square roots of the weights
combine before applying the Schur cube to centered coordinate functions. -/

variable {N k : ℕ}

def schurCube (S : Section N k) := S.P ⊙ (S.P ⊙ S.P)

theorem schurCube_psd (S : Section N k) : (schurCube S).PosSemidef := by
  have hp : S.P.PosSemidef := by
    simpa [Section.P] using Matrix.posSemidef_conjTranspose_mul_self S.A
  exact hp.hadamard (hp.hadamard hp)

theorem schurCube_trace (S : Section N k) : (schurCube S).trace ≤ S.m * S.δ := by
  simpa [schurCube, Matrix.trace, Section.ρ, pow_succ', mul_assoc] using S.cube_sum_le

theorem schurCube_opNorm (S : Section N k) : Weighted.opNorm (schurCube S) ≤ S.m ^ 2 := by
  refine Projection.opNorm_of_diagonal (schurCube_psd S)
    (Weighted.schur_diagonal (Projection.complement_psd S.rows) (Projection.F_psd S.A))
    (sq_nonneg _) ?_
  intro i
  change S.ρ i * S.ρ i ≤ S.m ^ 2
  rw [← sq]
  exact pow_le_pow_left₀ (S.ρ_nonneg i) (S.ρ_le_m i) 2

/-- Continuity on the closed interval suffices. No measurability of the
chosen extensions outside the cube is required. -/
theorem bilinear_integrable (S : Section N k) (F : Matrix (Fin N) (Fin N) ℝ)
    {p q : Fin N → ℝ → ℝ} (hp : ∀ i, ContinuousOn (p i) I)
    (hq : ∀ i, ContinuousOn (q i) I) :
    Integrable (fun z => eval p (S.X z) ⬝ᵥ (F *ᵥ eval q (S.X z))) S.law := by
  have hx : Continuous S.X := (PiLp.continuous_ofLp 2 _).comp S.continuous_embed
  have hev {f : Fin N → ℝ → ℝ} (hf : ∀ i, ContinuousOn (f i) I) (i : Fin N) :
      ContinuousOn (fun z => eval f (S.X z) i) S.K :=
    (hf i).comp ((continuous_apply i).comp hx).continuousOn
      (fun _ hz => abs_le.mp (hz i))
  have hc : ContinuousOn (fun z => eval p (S.X z) ⬝ᵥ (F *ᵥ eval q (S.X z))) S.K := by
    simp only [dotProduct, mulVec]
    exact continuousOn_finsetSum _ fun i _ => (hev hp i).mul
      (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hev hq j))
  exact (hc.integrableOn_compact S.compact (μ := volume)).smul_measure
    (ENNReal.inv_ne_top.mpr ((measureReal_ne_zero_iff S.compact.measure_lt_top.ne).mp S.vol_pos.ne'))

/-- Young's inequality for a PSD form is applied *inside* the integral. -/
theorem integral_abs_bilinear_le (S : Section N k) {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : F.PosSemidef) {p q : Fin N → ℝ → ℝ}
    (hp : ∀ i, ContinuousOn (p i) I) (hq : ∀ i, ContinuousOn (q i) I)
    {B : ℝ}
    (h₁ : (∫ z, eval p (S.X z) ⬝ᵥ (F *ᵥ eval p (S.X z)) ∂S.law) ≤ B)
    (h₂ : (∫ z, eval q (S.X z) ⬝ᵥ (F *ᵥ eval q (S.X z)) ∂S.law) ≤ B) :
    (∫ z, |eval p (S.X z) ⬝ᵥ (F *ᵥ eval q (S.X z))| ∂S.law) ≤ B := by
  have h := integral_mono ((bilinear_integrable S F hp hq).abs.const_mul 2)
    ((bilinear_integrable S F hp hp).add (bilinear_integrable S F hq hq))
    (fun z => Weighted.quadratic_young hF (eval p (S.X z)) (eval q (S.X z)))
  rw [integral_const_mul, integral_add' (bilinear_integrable S F hp hp)
    (bilinear_integrable S F hq hq)] at h
  linarith only [h, h₁, h₂]

theorem schurCube_cost (S : Section N k) {M : ℝ} (hM : 0 ≤ M) :
    2 * (schurCube S).trace + 25 * M * S.δ * Weighted.opNorm (schurCube S) ≤
      (2 + 25 * M) * S.m * S.δ := by
  have hn := S.m_pos.le
  have hd := S.δ_pos.le
  have ho := (schurCube_opNorm S).trans (show S.m ^ 2 ≤ S.m by nlinarith [Cubic.section_m_le_one S])
  linarith only [schurCube_trace S, mul_le_mul_of_nonneg_left ho
    (show 0 ≤ 25 * M * S.δ by positivity)]

/-! The left factor is normalized by two. Both right factors need no
rescaling, since the weighted test vanishes at both endpoints. -/

def left (t : ℝ) := (1/2 : ℝ) * (t * scalarWeight t)
def right (f : ℝ → ℝ) (t : ℝ) := t * weightedTest f t

theorem left_smooth {n} : ContDiffOn ℝ n left I := by
  unfold left scalarWeight
  fun_prop

theorem left_mean : mean left = 0 := by
  apply Primitives.avg_odd
  intro t _
  simp [left, scalarWeight]

theorem left_bound {t : ℝ} (ht : t ∈ I) : |left t| ≤ 1 := by
  rw [left, abs_mul, abs_mul, abs_of_nonneg (Projection.scalarWeight_nonneg ht),
    abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  have h := mul_le_of_le_one_right (abs_nonneg t)
    (show scalarWeight t ≤ 1 from sub_le_self _ (sq_nonneg _))
  linarith only [h, abs_le.mpr ht]

theorem left_deriv {t : ℝ} (ht : t ∈ I) : |derivWithin left I t| ≤ 1 := by
  have hd : HasDerivAt left ((1/2 : ℝ) * (1 * scalarWeight t + t * (-2 * t))) t :=
    ((hasDerivAt_id' t).mul (Projection.scalarWeight_deriv t)).const_mul _
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) t ht),
    abs_le, scalarWeight]
  constructor <;> nlinarith [ht.1, ht.2]

section Scalar
variable {f : ℝ → ℝ} {t : ℝ}

theorem weighted_smooth {n} (hf : ContDiffOn ℝ n f I) :
    ContDiffOn ℝ n (weightedTest f) I := by
  unfold weightedTest scalarWeight
  fun_prop

theorem right_smooth {n} (hf : ContDiffOn ℝ n f I) : ContDiffOn ℝ n (right f) I :=
  contDiffOn_id.mul (weighted_smooth hf)

theorem weighted_mean (ho : ∀ x ∈ I, f (-x) = -f x) : mean (weightedTest f) = 0 := by
  apply Primitives.avg_odd
  intro t ht
  simp [weightedTest, scalarWeight, ho t ht]

theorem right_mean (he : ∀ x ∈ I, f (-x) = f x) : mean (right f) = 0 := by
  apply Primitives.avg_odd
  intro t ht
  simp [right, weightedTest, scalarWeight, he t ht]

theorem weighted_boundary (hf : DifferentiableOn ℝ f I)
    (hd : ∀ x ∈ I, |derivWithin (weightedTest f) I x| ≤ 1) (ht : t ∈ I) :
    |weightedTest f t| + |t| ≤ 1 := by
  have h (a : ℝ) (ha : a ∈ I) (hz : weightedTest f a = 0) :
      |weightedTest f t| ≤ |t - a| := by
    have hm := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le
      (Projection.weightedTest_diff hf) (fun x hx => by
        rw [Real.norm_eq_abs]
        exact hd x hx) ha ht
    rwa [hz, sub_zero, one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hm
  rcases le_total t 0 with hn | hp
  · have hm := h (-1) (by norm_num [Primitives.I]) (by norm_num [weightedTest, scalarWeight])
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at hm
    rw [abs_of_nonpos hn]
    linarith
  · have hm := h 1 (by norm_num [Primitives.I]) (by norm_num [weightedTest, scalarWeight])
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2)] at hm
    rw [abs_of_nonneg hp]
    linarith

theorem weighted_bound (hf : DifferentiableOn ℝ f I)
    (hd : ∀ x ∈ I, |derivWithin (weightedTest f) I x| ≤ 1) (ht : t ∈ I) :
    |weightedTest f t| ≤ 1 :=
  (Projection.weightedTest_bound hf hd ht).trans (sub_le_self _ (sq_nonneg _))

theorem right_bound (hf : DifferentiableOn ℝ f I)
    (hd : ∀ x ∈ I, |derivWithin (weightedTest f) I x| ≤ 1) (ht : t ∈ I) :
    |right f t| ≤ 1 := by
  rw [right, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg t) (weighted_bound hf hd ht)).trans
    (abs_le.mpr ht)

theorem right_deriv (hf : DifferentiableOn ℝ f I)
    (hd : ∀ x ∈ I, |derivWithin (weightedTest f) I x| ≤ 1) (ht : t ∈ I) :
    |derivWithin (right f) I t| ≤ 1 := by
  have hm : HasDerivWithinAt (right f)
      (1 * weightedTest f t + t * derivWithin (weightedTest f) I t) I t :=
    (hasDerivAt_id' t).hasDerivWithinAt.mul
      ((Projection.weightedTest_diff hf) t ht).hasDerivWithinAt
  rw [hm.derivWithin (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) t ht), one_mul]
  refine (abs_add_le _ _).trans (le_trans ?_ (weighted_boundary hf hd ht))
  rw [abs_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg t) (hd t ht))

end Scalar

/-- The right coordinate includes the weight. In the two applications it
is respectively w h or t w v. -/
def frozen (S : Section N k) (q : Fin N → ℝ → ℝ) (x : Fin N → ℝ) : ℝ :=
  (3/2 : ℝ)^3 * ∑ i, ∑ j, (x i * weight x i) * S.P i j ^ 3 * q j (x j)

theorem frozen_eq (S : Section N k) (q : Fin N → ℝ → ℝ) (x : Fin N → ℝ) :
    frozen S q x =
      (27/4 : ℝ) * (eval (fun _ => left) x ⬝ᵥ (schurCube S *ᵥ eval q x)) := by
  simp only [frozen, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [eval, left, scalarWeight, weight, schurCube, hadamard_apply]
  ring

theorem frozen_integrable (S : Section N k) {q : Fin N → ℝ → ℝ}
    (hq : ∀ i, ContinuousOn (q i) I) :
    Integrable (fun z => |frozen S q (S.X z)|) S.law := by
  simp_rw [frozen_eq]
  exact ((bilinear_integrable S (schurCube S) (p := fun _ => left)
    (fun _ => (left_smooth (n := 1)).continuousOn) hq).const_mul _).abs

def frozenConstant (M : ℝ) : ℝ := 27 / 4 * (2 + 25 * M)

theorem frozenConstant_nonneg {M : ℝ} (hM : 0 ≤ M) : 0 ≤ frozenConstant M := by
  unfold frozenConstant
  positivity

/-- Only these two instances of the moment bound enter the estimate. -/
theorem integral_frozen_of_moments (S : Section N k) {M : ℝ} (hM : 0 ≤ M)
    {q : Fin N → ℝ → ℝ} (hq : ∀ i, ContinuousOn (q i) I)
    (h₁ : (∫ z, eval (fun _ => left) (S.X z) ⬝ᵥ
      (schurCube S *ᵥ eval (fun _ => left) (S.X z)) ∂S.law) ≤
        2 * (schurCube S).trace + 25 * M * S.δ * Weighted.opNorm (schurCube S))
    (h₂ : (∫ z, eval q (S.X z) ⬝ᵥ (schurCube S *ᵥ eval q (S.X z)) ∂S.law) ≤
        2 * (schurCube S).trace + 25 * M * S.δ * Weighted.opNorm (schurCube S)) :
    (∫ z, |frozen S q (S.X z)| ∂S.law) ≤ frozenConstant M * S.m * S.δ := by
  have h := integral_abs_bilinear_le S (schurCube_psd S) (p := fun _ => left)
    (fun _ => (left_smooth (n := 1)).continuousOn) hq h₁ h₂
  simp_rw [frozen_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 27/4)]
  rw [integral_const_mul, frozenConstant]
  linarith only [h.trans (schurCube_cost S hM)]

/-! Identification of the two actual frozen cubics in §5. -/

theorem cubic_Rstar_eq (S : Section N k) (h : Fin N → ℝ → ℝ) (x : Fin N → ℝ)
    (hw : ∀ i, 0 ≤ weight x i) :
    Cubic.cubic (weight x) (Matrix.of fun i j => x i * eval h x j)
      (Cubic.starP S.P) (Rstar S.A (weight x)) =
        frozen S (fun i => weightedTest (h i)) x := by
  rw [Cubic.cubic, frozen, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.of_apply, Projection.Rstar_entry S.A hw, Cubic.starP, Matrix.smul_apply,
    smul_eq_mul]
  change x i * eval h x j * Real.sqrt (weight x i * weight x j) * (3/2 * S.P i j)^2 *
    (Real.sqrt (weight x i * weight x j) * (3/2 * S.P i j)) =
    (3/2 : ℝ)^3 * (x i * weight x i * S.P i j ^ 3 * (weight x j * eval h x j))
  calc
    _ = x i * eval h x j * (Real.sqrt (weight x i * weight x j))^2 * (3/2 * S.P i j)^3 :=
      by ring
    _ = _ := by rw [Real.sq_sqrt (mul_nonneg (hw i) (hw j))]; ring

theorem cubic_Λstar_transpose_eq (S : Section N k) (v : Fin N → ℝ → ℝ) (x : Fin N → ℝ)
    (hw : ∀ i, 0 ≤ weight x i) :
    Cubic.cubic (weight x) (Matrix.of fun i j => x i * x j) (Cubic.starP S.P)
      (Λstar S.A (weight x) (eval v x) 0)ᵀ =
        frozen S (fun i => right (v i)) x := by
  have hs : (Rstar S.A (weight x))ᵀ = Rstar S.A (weight x) := by
    simp [Rstar, Tangent.rootW, Pstar, Matrix.mul_assoc]
  calc
    _ = Cubic.cubic (weight x) (Matrix.of fun i j => x i * eval (fun a t => t * v a t) x j)
          (Cubic.starP S.P) (Rstar S.A (weight x)) := by
      unfold Cubic.cubic
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have he : Rstar S.A (weight x) j i = Rstar S.A (weight x) i j :=
        congrFun (congrFun hs i) j
      rw [Matrix.of_apply, Matrix.of_apply, Matrix.transpose_apply, Λstar, Projection.D,
        Matrix.diagonal_mul, sub_zero, he]
      simp only [eval]
      ring
    _ = _ := by
      rw [cubic_Rstar_eq S _ x hw]
      have he : (fun i => weightedTest (fun t => t * v i t)) = (fun i => right (v i)) := by
        funext i t
        unfold right weightedTest
        ring
      rw [he]

/-- The other orientation has the same integrand by symmetry of xᵢxⱼ
and of the frozen projection. -/
theorem cubic_Λstar_eq (S : Section N k) (v : Fin N → ℝ → ℝ) (x : Fin N → ℝ)
    (hw : ∀ i, 0 ≤ weight x i) :
    Cubic.cubic (weight x) (Matrix.of fun i j => x i * x j) (Cubic.starP S.P)
      (Λstar S.A (weight x) (eval v x) 0) =
        frozen S (fun i => right (v i)) x := by
  rw [← cubic_Λstar_transpose_eq S v x hw]
  unfold Cubic.cubic
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : S.P j i = S.P i j := congrFun (congrFun S.projection_symm i) j
  simp only [Matrix.of_apply, Matrix.transpose_apply, Cubic.starP, Matrix.smul_apply,
    smul_eq_mul, he, mul_comm (x j) (x i), mul_comm (weight x j) (weight x i)]

section SectionLaw
variable (S : Section N k)

/-- The integrability input iF for the R case of Cubic.cubicreplace_section. -/
theorem integrable_abs_cubic_Rstar {h : Fin N → ℝ → ℝ} (hc : ∀ i, ContinuousOn (h i) I) :
    Integrable (fun z => |Cubic.cubic (weight (S.X z))
      (Matrix.of fun i j => S.X z i * eval h (S.X z) j)
      (Cubic.starP S.P) (Rstar S.A (weight (S.X z)))|) S.law := by
  have hw : ContinuousOn scalarWeight I := by unfold scalarWeight; fun_prop
  refine (frozen_integrable S (q := fun i => weightedTest (h i))
    (fun i => hw.mul (hc i))).congr ?_
  filter_upwards [S.ae_open] with z hz
  rw [cubic_Rstar_eq S h _ (Projection.weight_nonneg hz)]

theorem integrable_abs_cubic_Λstar_transpose {v : Fin N → ℝ → ℝ}
    (hc : ∀ i, ContinuousOn (v i) I) :
    Integrable (fun z => |Cubic.cubic (weight (S.X z))
      (Matrix.of fun i j => S.X z i * S.X z j) (Cubic.starP S.P)
      (Λstar S.A (weight (S.X z)) (eval v (S.X z)) 0)ᵀ|) S.law := by
  have hw : ContinuousOn scalarWeight I := by unfold scalarWeight; fun_prop
  refine (frozen_integrable S (q := fun i => right (v i))
    (fun i => continuousOn_id.mul (hw.mul (hc i)))).congr ?_
  filter_upwards [S.ae_open] with z hz
  rw [cubic_Λstar_transpose_eq S v _ (Projection.weight_nonneg hz)]

theorem integrable_abs_cubic_Λstar {v : Fin N → ℝ → ℝ} (hc : ∀ i, ContinuousOn (v i) I) :
    Integrable (fun z => |Cubic.cubic (weight (S.X z))
      (Matrix.of fun i j => S.X z i * S.X z j) (Cubic.starP S.P)
      (Λstar S.A (weight (S.X z)) (eval v (S.X z)) 0)|) S.law := by
  refine (integrable_abs_cubic_Λstar_transpose S hc).congr ?_
  filter_upwards [S.ae_open] with z hz
  rw [cubic_Λstar_transpose_eq S v _ (Projection.weight_nonneg hz),
    cubic_Λstar_eq S v _ (Projection.weight_nonneg hz)]

end SectionLaw

section Polycoordinate

/- The same argument handles the C¹ and smooth versions of polycoordinate.
Only differentiability of the original tests uses n ≠ 0. -/
variable {n : WithTop ℕ∞} (S : Section N k) {M : ℝ} (hM : 0 ≤ M)
  (hp : ∀ F : Matrix (Fin N) (Fin N) ℝ, F.PosSemidef →
    ∀ p : Fin N → ℝ → ℝ, (∀ i, ContDiffOn ℝ n (p i) I) →
      (∀ i, mean (p i) = 0) → (∀ i, ∀ t ∈ I, |p i t| ≤ 1) →
      (∀ i, ∀ t ∈ I, |derivWithin (p i) I t| ≤ 1) →
      (∫ z, eval p (S.X z) ⬝ᵥ (F *ᵥ eval p (S.X z)) ∂S.law) ≤
        2 * F.trace + 25 * M * S.δ * Weighted.opNorm F)

include hM hp

theorem integral_frozen {q : Fin N → ℝ → ℝ}
    (hq : ∀ i, ContDiffOn ℝ n (q i) I) (hmean : ∀ i, mean (q i) = 0)
    (hb : ∀ i, ∀ t ∈ I, |q i t| ≤ 1)
    (hd : ∀ i, ∀ t ∈ I, |derivWithin (q i) I t| ≤ 1) :
    (∫ z, |frozen S q (S.X z)| ∂S.law) ≤ frozenConstant M * S.m * S.δ :=
  integral_frozen_of_moments S hM (fun i => (hq i).continuousOn)
    (hp _ (schurCube_psd S) (fun _ => left) (fun _ => left_smooth) (fun _ => left_mean)
      (fun _ _ ht => left_bound ht) (fun _ _ ht => left_deriv ht))
    (hp _ (schurCube_psd S) q hq hmean hb hd)

theorem integral_frozen_odd {h : Fin N → ℝ → ℝ}
    (hc : ∀ i, ContDiffOn ℝ n (h i) I) (ho : ∀ i, ∀ t ∈ I, h i (-t) = -h i t)
    (hd : ∀ i, ∀ t ∈ I, |derivWithin (weightedTest (h i)) I t| ≤ 1)
    (hn : n ≠ 0 := by simp) :
    (∫ z, |frozen S (fun i => weightedTest (h i)) (S.X z)| ∂S.law) ≤
      frozenConstant M * S.m * S.δ := by
  have hf i := (hc i).differentiableOn hn
  exact integral_frozen S hM hp (fun i => weighted_smooth (hc i)) (fun i => weighted_mean (ho i))
    (fun i _ ht => weighted_bound (hf i) (hd i) ht) hd

theorem integral_frozen_even {v : Fin N → ℝ → ℝ}
    (hc : ∀ i, ContDiffOn ℝ n (v i) I) (he : ∀ i, ∀ t ∈ I, v i (-t) = v i t)
    (hd : ∀ i, ∀ t ∈ I, |derivWithin (weightedTest (v i)) I t| ≤ 1)
    (hn : n ≠ 0 := by simp) :
    (∫ z, |frozen S (fun i => right (v i)) (S.X z)| ∂S.law) ≤
      frozenConstant M * S.m * S.δ := by
  have hf i := (hc i).differentiableOn hn
  exact integral_frozen S hM hp (fun i => right_smooth (hc i)) (fun i => right_mean (he i))
    (fun i _ ht => right_bound (hf i) (hd i) ht) (fun i _ ht => right_deriv (hf i) (hd i) ht)

/-- The frozen R integral with the actual odd tests. -/
theorem integral_abs_cubic_Rstar {h : Fin N → ℝ → ℝ}
    (hc : ∀ i, ContDiffOn ℝ n (h i) I) (ho : ∀ i, ∀ t ∈ I, h i (-t) = -h i t)
    (hd : ∀ i, ∀ t ∈ I, |derivWithin (weightedTest (h i)) I t| ≤ 1)
    (hn : n ≠ 0 := by simp) :
    (∫ z, |Cubic.cubic (weight (S.X z))
      (Matrix.of fun i j => S.X z i * eval h (S.X z) j)
      (Cubic.starP S.P) (Rstar S.A (weight (S.X z)))| ∂S.law) ≤
        frozenConstant M * S.m * S.δ := by
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (integral_frozen_odd S hM hp hc ho hd hn)
  filter_upwards [S.ae_open] with z hz
  rw [cubic_Rstar_eq S h _ (Projection.weight_nonneg hz)]

/-- The frozen transposed Λ integral. For μ = 0 the right factor is t w v. -/
theorem integral_abs_cubic_Λstar_transpose {v : Fin N → ℝ → ℝ}
    (hc : ∀ i, ContDiffOn ℝ n (v i) I) (he : ∀ i, ∀ t ∈ I, v i (-t) = v i t)
    (hd : ∀ i, ∀ t ∈ I, |derivWithin (weightedTest (v i)) I t| ≤ 1)
    (hn : n ≠ 0 := by simp) :
    (∫ z, |Cubic.cubic (weight (S.X z))
      (Matrix.of fun i j => S.X z i * S.X z j) (Cubic.starP S.P)
      (Λstar S.A (weight (S.X z)) (eval v (S.X z)) 0)ᵀ| ∂S.law) ≤
        frozenConstant M * S.m * S.δ := by
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (integral_frozen_even S hM hp hc he hd hn)
  filter_upwards [S.ae_open] with z hz
  rw [cubic_Λstar_transpose_eq S v _ (Projection.weight_nonneg hz)]

theorem integral_abs_cubic_Λstar {v : Fin N → ℝ → ℝ}
    (hc : ∀ i, ContDiffOn ℝ n (v i) I) (he : ∀ i, ∀ t ∈ I, v i (-t) = v i t)
    (hd : ∀ i, ∀ t ∈ I, |derivWithin (weightedTest (v i)) I t| ≤ 1)
    (hn : n ≠ 0 := by simp) :
    (∫ z, |Cubic.cubic (weight (S.X z))
      (Matrix.of fun i j => S.X z i * S.X z j) (Cubic.starP S.P)
      (Λstar S.A (weight (S.X z)) (eval v (S.X z)) 0)| ∂S.law) ≤
        frozenConstant M * S.m * S.δ := by
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (integral_frozen_even S hM hp hc he hd hn)
  filter_upwards [S.ae_open] with z hz
  rw [cubic_Λstar_eq S v _ (Projection.weight_nonneg hz)]

end Polycoordinate

end CubeSections.FrozenCubic

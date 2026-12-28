-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CubeSections.Cubic
public import CubeSections.FieldDiv
public import CubeSections.InverseWeight
public import CubeSections.LinearIdentity
public import CubeSections.Projection

@[expose] public section
noncomputable section

namespace CubeSections.AppliedCubic

open Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius ContDiff
open Primitives (I)
open Tangent (P R l weight)
open Projection (Pstar Rstar Λstar)
open FieldDiv (val Tests oddCubic evenCubic diagCorrection)

/-! Section 5 under the section law. The constants for the two inverse moments
are uniform on m ≤ m₀ < 1/2. The projection moments and frozen cubic estimates
are separate numerical hypotheses. -/

variable {N k : ℕ} (S : Section N k) {g : Tests N} {μ m₀ CR CY F : ℝ}

def momentConstant (m₀ : ℝ) := (2 / (1 - Real.sqrt (2 * m₀))) ^ 2
def traceConstant (m₀ : ℝ) := 2 * (2 / (1 - Real.sqrt (2 * m₀)) + 1/2) ^ 2

def cubicConstant (m₀ CR CY F : ℝ) :=
  Cubic.replacementConstant (momentConstant m₀) (traceConstant m₀) CR CY + F

def correctionConstant (m₀ CR CY : ℝ) :=
  momentConstant m₀ + 3 * (8 * CR + 2 * CY) + 16 * traceConstant m₀

def frozenOdd (g : Tests N) (x : Fin N → ℝ) : ℝ :=
  Cubic.cubic (weight x) (Matrix.of fun i j => x i * val g x j)
    (Pstar S.A) (Rstar S.A (weight x))

def frozenEven (g : Tests N) (μ : ℝ) (x : Fin N → ℝ) : ℝ :=
  Cubic.cubic (weight x) (Matrix.of fun i j => x i * x j)
    (Pstar S.A) (Λstar S.A (weight x) (val g x) μ)ᵀ

theorem ae_weight : ∀ᵐ z ∂S.law, ∀ i, 0 ≤ weight (S.X z) i :=
  S.ae_open.mono fun _ h => Projection.weight_nonneg h

theorem ae_weight_le : ∀ᵐ z ∂S.law, ∀ i, weight (S.X z) i ≤ 1 :=
  Filter.Eventually.of_forall fun _ => Tangent.weight_le_one _

theorem ae_val (hg : ∀ i, ∀ t ∈ I, |g i t| ≤ 1) :
    ∀ᵐ z ∂S.law, ∀ i, |val g (S.X z) i| ≤ 1 :=
  S.ae_open.mono fun _ h i => hg i _ (abs_le.mp (h i).le)

theorem ae_centered (hg : ∀ i, ∀ t ∈ I, |g i t| ≤ 1) (hμ : |μ| ≤ 1) :
    ∀ᵐ z ∂S.law, ∀ i, |val g (S.X z) i - μ| ≤ 2 :=
  (ae_val S hg).mono fun _ h => Projection.D_bound h hμ

theorem moment_bound (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    S.M ≤ momentConstant m₀ * S.δ :=
  S.M_le_uniform hm h₀ (LinearIdentity.sum_Dcoord_sq_le S (hm.trans_lt h₀))

theorem trace_bound (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    S.J ≤ traceConstant m₀ * S.δ :=
  S.J_le_uniform hm h₀ (LinearIdentity.sum_Dcoord_sq_le S (hm.trans_lt h₀))

theorem discrepancy_bound (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    (∫ z, InverseWeight.discrepancy S.A (weight (S.X z)) ∂S.law) ≤
      traceConstant m₀ * S.m * S.δ :=
  (S.discrepancy_le_mJ (hm.trans_lt h₀)).trans
    ((mul_le_mul_of_nonneg_left (trace_bound S hm h₀) S.m_pos.le).trans_eq (by ring))

theorem badindices (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    (∫ z, ∑ i with 3 * S.m < l S.A (weight (S.X z)) i,
      weight (S.X z) i * l S.A (weight (S.X z)) i ^ 2 ∂S.law) ≤
        4 * traceConstant m₀ * S.m * S.δ :=
  Projection.badindices S (ae_weight S) (S.J_integrable (hm.trans_lt h₀))
    (trace_bound S hm h₀)

theorem R_integrable (hm : S.m < 1/2) :
    Integrable (fun z => ‖R S.A (weight (S.X z)) - Rstar S.A (weight (S.X z))‖ ^ 2) S.law :=
  Projection.R_error_integrable S.rows (Projection.weight_measurable S.measurable_X)
    (ae_weight S) (ae_weight_le S) (S.J_integrable hm)

theorem R_bound (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2) :
    (∫ z, ‖R S.A (weight (S.X z)) - Rstar S.A (weight (S.X z))‖ ^ 2 ∂S.law) ≤
      traceConstant m₀ * S.δ :=
  Projection.projreplace_R S (ae_weight S) (ae_weight_le S)
    (S.J_integrable (hm.trans_lt h₀)) (trace_bound S hm h₀)

theorem Λ_integrable (hm : S.m < 1/2) (hc : ∀ i, ContinuousOn (g i) I)
    (hg : ∀ i, ∀ t ∈ I, |g i t| ≤ 1) (hμ : |μ| ≤ 1) :
    Integrable (fun z => ‖FieldDiv.Λ S.A (weight (S.X z)) (val g (S.X z)) -
      Λstar S.A (weight (S.X z)) (val g (S.X z)) μ‖ ^ 2) S.law :=
  Projection.Λ_eval_integrable S S.measurable_X S.ae_open hc
    (ae_centered S hg hμ) (S.J_integrable hm)

/-! The frozen sums use the order of the indices in FieldDiv. In
particular the even test is evaluated at j after transposition. -/

private theorem coord_cont (i : Fin N) : ContinuousOn (fun z => S.X z i) S.K :=
  ((continuous_apply i).comp S.X_cont).continuousOn

private theorem val_cont (hg : ∀ i, ContDiffOn ℝ ∞ (g i) I) (i : Fin N) :
    ContinuousOn (fun z => val g (S.X z) i) S.K :=
  (hg i).continuousOn.comp (coord_cont S i) (fun _ hz => abs_le.mp (hz i))

private theorem weight_cont (i : Fin N) :
    ContinuousOn (fun z => weight (S.X z) i) S.K :=
  continuousOn_const.sub ((coord_cont S i).pow 2)

private theorem Rstar_cont (i j : Fin N) :
    ContinuousOn (fun z => Rstar S.A (weight (S.X z)) i j) S.K := by
  simp only [Rstar, Tangent.rootW, Matrix.mul_diagonal, Matrix.diagonal_mul]
  exact ((weight_cont S i).sqrt.mul continuousOn_const).mul (weight_cont S j).sqrt

private theorem frozen_integrable {d Y : E (N-k) → Matrix (Fin N) (Fin N) ℝ}
    (hd : ∀ i j, ContinuousOn (fun z => d z i j) S.K)
    (hy : ∀ i j, ContinuousOn (fun z => Y z i j) S.K) :
    Integrable (fun z => |Cubic.cubic (weight (S.X z)) (d z) (Pstar S.A) (Y z)|) S.law := by
  have hc : ContinuousOn (fun z => Cubic.cubic (weight (S.X z)) (d z) (Pstar S.A) (Y z))
      S.K := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    exact (((hd i j).mul ((weight_cont S i).mul (weight_cont S j)).sqrt).mul
      continuousOn_const).mul (hy i j)
  exact (hc.abs.integrableOn_compact S.compact (μ := volume)).smul_measure
    (ENNReal.inv_ne_top.mpr ((measureReal_ne_zero_iff S.compact.measure_lt_top.ne).mp S.vol_pos.ne'))

theorem frozenOdd_integrable (hg : ∀ i, ContDiffOn ℝ ∞ (g i) I) :
    Integrable (fun z => |frozenOdd S g (S.X z)|) S.law :=
  frozen_integrable S (d := fun z => Matrix.of fun i j => S.X z i * val g (S.X z) j)
    (Y := fun z => Rstar S.A (weight (S.X z)))
    (fun i j => (coord_cont S i).mul (val_cont S hg j)) (Rstar_cont S)

theorem frozenEven_integrable (hg : ∀ i, ContDiffOn ℝ ∞ (g i) I) :
    Integrable (fun z => |frozenEven S g 0 (S.X z)|) S.law := by
  refine frozen_integrable S (d := fun z => Matrix.of fun i j => S.X z i * S.X z j)
    (Y := fun z => (Λstar S.A (weight (S.X z)) (val g (S.X z)) 0)ᵀ)
    (fun i j => (coord_cont S i).mul (coord_cont S j)) ?_
  intro i j
  simp only [Matrix.transpose_apply, Λstar, Projection.D, Matrix.diagonal_mul, sub_zero]
  exact (val_cont S hg j).mul (Rstar_cont S j i)

theorem frozen_nonneg {f : E (N-k) → ℝ} (h : (∫ z, |f z| ∂S.law) ≤ F * S.m * S.δ) :
    0 ≤ F := by
  have hn : 0 ≤ F * S.m * S.δ := (integral_nonneg fun _ => abs_nonneg _).trans h
  by_contra! hneg
  exact (not_lt_of_ge hn) (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg S.m_pos) S.δ_pos)

theorem test_bound (hg : ∀ i, ContDiffOn ℝ ∞ (g i) I)
    (hd : ∀ i t, t ∈ I → |Primitives.fieldDeriv (g i) t| ≤ 1) :
    ∀ i, ∀ t ∈ I, |g i t| ≤ 1 :=
  fun i _ ht => Projection.test_bound ((hg i).differentiableOn (by simp)) (hd i) ht

/-- The diagonal defect is dominated by twice the weighted second moment.
Measurability of a test outside the closed interval is unnecessary. -/
theorem diagDefect_integrable (hm : S.m < 1/2)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) I)
    (hd : ∀ i t, t ∈ I → |Primitives.fieldDeriv (g i) t| ≤ 1) :
    Integrable (fun z => Cubic.diagDefect (weight (S.X z)) (l S.A (weight (S.X z)))
      (fun i => val g (S.X z) i - 0)
      (FieldDiv.Λ S.A (weight (S.X z)) (val g (S.X z)))) S.law := by
  obtain ⟨V, mv, he⟩ := Projection.test_eval_aeMeasurable S.measurable_X S.ae_open
    (fun i => (hg i).continuousOn)
  have mw := Projection.weight_measurable S.measurable_X
  have ml := FieldDiv.measurable_l S
  have hmeas : Measurable (fun z => Cubic.diagDefect (weight (S.X z))
      (l S.A (weight (S.X z))) (fun i => V z i - 0)
      (Projection.Λ S.A (weight (S.X z)) (V z))) := by
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    have hli := (measurable_pi_apply i).comp ml
    have hwi := (measurable_pi_apply i).comp mw
    have hvi := (measurable_pi_apply i).comp mv
    exact hli.mul ((Projection.Λ_entry_measurable S.A mw mv i i).sub
      (((hvi.sub measurable_const).mul hwi).mul hli)).abs
  refine ((S.M_integrable hm).const_mul 2).mono' (hmeas.aestronglyMeasurable.congr ?_) ?_
  · filter_upwards [he] with z h
    rw [← h]
    rfl
  · filter_upwards [LinearIdentity.ae_unit S, ae_weight S,
      ae_centered S (test_bound hg hd) (by norm_num : |(0 : ℝ)| ≤ 1)] with z hu hw hv
    have hl := Tangent.l_nonneg S.A hw
    rw [Real.norm_eq_abs, Cubic.diagDefect, abs_of_nonneg (Finset.sum_nonneg
      fun i _ => mul_nonneg (hl i) (abs_nonneg _)), Tangent.Mstar, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change l S.A (weight (S.X z)) i *
      |Projection.Λ S.A (weight (S.X z)) (val g (S.X z)) i i -
        (val g (S.X z) i - 0) * weight (S.X z) i * l S.A (weight (S.X z)) i| ≤ _
    rw [Projection.Λ_diag_error hu hw, abs_neg]
    have h := Cubic.sandwich_diag (Tangent.R_symm S.A _) (Tangent.R_idem hu hw) hv i
    rw [Projection.R_diag S.A hw] at h
    exact (mul_le_mul_of_nonneg_left h (hl i)).trans_eq (by ring)

section Substitution

variable (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) I)
    (hd : ∀ i t, t ∈ I → |Primitives.fieldDeriv (g i) t| ≤ 1)
    (hR : (∫ z, ‖R S.A (weight (S.X z)) - Rstar S.A (weight (S.X z))‖ ^ 2 ∂S.law) ≤
      CR * S.δ)
    (hΛ : (∫ z, ‖Projection.Λ S.A (weight (S.X z)) (Projection.eval g (S.X z)) -
      Λstar S.A (weight (S.X z)) (Projection.eval g (S.X z)) 0‖ ^ 2 ∂S.law) ≤ CY * S.δ)

include hm h₀ hg hd hR

/-- The odd substitution uses the R estimate twice. -/
theorem oddCubic_of_bounds
    (hF : (∫ z, |frozenOdd S g (S.X z)| ∂S.law) ≤ F * S.m * S.δ) :
    (∫ z, |oddCubic S.A g (S.X z)| ∂S.law) ≤ cubicConstant m₀ CR CR F * S.scale := by
  have ht := hm.trans_lt h₀
  have ir := R_integrable S ht
  refine Cubic.cubicreplace_section (μ := S.law)
    (W := fun z => weight (S.X z)) (B := fun z => P S.A (weight (S.X z)))
    (D := fun z => Matrix.of fun i j => S.X z i * val g (S.X z) j)
    (U := fun z => R S.A (weight (S.X z))) (V := fun z => Rstar S.A (weight (S.X z)))
    S (ae_weight S) (ae_weight_le S) (Filter.Eventually.of_forall fun _ => Tangent.P_symm _ _)
    ((LinearIdentity.ae_unit S).mono fun _ h => Tangent.PWP h) ?_ ?_ ?_
    (S.M_integrable ht) (S.discrepancy_integrable ht) ir ir (moment_bound S hm h₀)
    (discrepancy_bound S hm h₀) hR hR (frozen_nonneg S hF) (frozenOdd_integrable S hg) hF
  · filter_upwards [LinearIdentity.ae_unit S, ae_weight S] with z u w
    exact Projection.R_entry_le u w
  · filter_upwards [LinearIdentity.ae_unit S, ae_weight S] with z u w
    exact Projection.R_row_col_le u w
  · filter_upwards [S.ae_open, ae_val S (test_bound hg hd)] with z x v
    exact Cubic.product_test (fun i => (x i).le) v

include hΛ

/-- The even substitution uses Λᵀ. The transpose preserves the error in
squared Frobenius norm. -/
theorem evenCubic_of_bounds
    (hF : (∫ z, |frozenEven S g 0 (S.X z)| ∂S.law) ≤ F * S.m * S.δ) :
    (∫ z, |evenCubic S.A g (S.X z)| ∂S.law) ≤ cubicConstant m₀ CR CY F * S.scale := by
  have ht := hm.trans_lt h₀
  have hv := test_bound hg hd
  refine Cubic.cubicreplace_section (μ := S.law) (CY := CY)
    (W := fun z => weight (S.X z)) (B := fun z => P S.A (weight (S.X z)))
    (D := fun z => Matrix.of fun i j => S.X z i * S.X z j)
    (U := fun z => (Projection.Λ S.A (weight (S.X z)) (val g (S.X z)))ᵀ)
    (V := fun z => (Λstar S.A (weight (S.X z)) (val g (S.X z)) 0)ᵀ)
    S (ae_weight S) (ae_weight_le S) (Filter.Eventually.of_forall fun _ => Tangent.P_symm _ _)
    ((LinearIdentity.ae_unit S).mono fun _ h => Tangent.PWP h) ?_ ?_ ?_
    (S.M_integrable ht) (S.discrepancy_integrable ht) (R_integrable S ht) ?_
    (moment_bound S hm h₀) (discrepancy_bound S hm h₀) hR ?_
    (frozen_nonneg S hF) (frozenEven_integrable S hg) hF
  · filter_upwards [LinearIdentity.ae_unit S, ae_weight S, ae_val S hv] with z u w v
    exact Projection.Λ_transpose_entry u w v
  · filter_upwards [LinearIdentity.ae_unit S, ae_weight S, ae_val S hv] with z u w v
    exact Projection.Λ_transpose_row_col u w v
  · filter_upwards [S.ae_open] with z x
    exact Cubic.product_test (fun i => (x i).le) (fun i => (x i).le)
  · simp only [Cubic.transpose_frobenius]
    exact Λ_integrable S ht (fun i => (hg i).continuousOn) hv (by norm_num : |(0 : ℝ)| ≤ 1)
  · simp only [Cubic.transpose_frobenius]
    exact hΛ

theorem diagDefect_of_bounds :
    (∫ z, Cubic.diagDefect (weight (S.X z)) (l S.A (weight (S.X z)))
      (fun i => val g (S.X z) i - 0)
      (FieldDiv.Λ S.A (weight (S.X z)) (val g (S.X z))) ∂S.law) ≤
      correctionConstant m₀ CR CY / 2 * S.scale := by
  have ht := hm.trans_lt h₀
  have hv := test_bound hg hd
  have hzero : |(0 : ℝ)| ≤ 1 := by norm_num
  refine Cubic.diagreplace (μ := S.law) (ρ := S.ρ)
    (W := fun z => weight (S.X z)) (L := fun z => l S.A (weight (S.X z)))
    (A := fun z i => val g (S.X z) i - 0)
    (Q := fun z => R S.A (weight (S.X z))) (Q' := fun z => Rstar S.A (weight (S.X z)))
    (Λ := fun z => FieldDiv.Λ S.A (weight (S.X z)) (val g (S.X z)))
    S.m_pos.le (Cubic.section_m_le_one S) S.ρ_nonneg S.ρ_le_m (ae_weight S) ?_
    (ae_centered S hv hzero) (Filter.Eventually.of_forall fun _ => Tangent.R_symm _ _)
    ?_ ?_ ?_ (S.M_integrable ht) (S.discrepancy_integrable ht)
    (moment_bound S hm h₀) (discrepancy_bound S hm h₀) (R_integrable S ht)
    (Λ_integrable S ht (fun i => (hg i).continuousOn) hv hzero) hR hΛ
  · exact (ae_weight S).mono fun _ w => Tangent.l_nonneg _ w
  · filter_upwards [LinearIdentity.ae_unit S, ae_weight S] with z u w
    exact Tangent.R_idem u w
  · exact (ae_weight S).mono fun _ w => Projection.R_diag _ w
  · filter_upwards [LinearIdentity.ae_unit S, ae_weight S] with z u w
    exact Projection.Λ_eq u w _ 0

/-- Signed diagonal correction in FieldDiv.even_residual. The factor 2
comes from the maximum of |3 w - 2| on the closed cube. -/
theorem diagCorrection_of_bounds :
    |∫ z, diagCorrection S.A g 0 (S.X z) ∂S.law| ≤ correctionConstant m₀ CR CY * S.scale := by
  have hi := diagDefect_integrable S (hm.trans_lt h₀) hg hd
  have h := norm_integral_le_of_norm_le (f := fun z => diagCorrection S.A g 0 (S.X z))
    (hi.const_mul 2) (by
      filter_upwards [ae_weight S, ae_weight_le S] with z hw hw1
      rw [Real.norm_eq_abs, FieldDiv.diagCorrection, Cubic.diagDefect, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have hb : |3 * weight (S.X z) i - 2| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith only [hw i, hw1 i]
      rw [abs_mul, abs_mul, abs_of_nonneg (Tangent.l_nonneg S.A hw i), mul_assoc]
      exact mul_le_mul_of_nonneg_right hb
        (mul_nonneg (Tangent.l_nonneg S.A hw i) (abs_nonneg _)))
  rw [Real.norm_eq_abs, integral_const_mul] at h
  linarith only [h, diagDefect_of_bounds S hm h₀ hg hd hR hΛ]

end Substitution

end CubeSections.AppliedCubic

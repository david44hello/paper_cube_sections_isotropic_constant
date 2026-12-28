-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.SpectralReduction
public import CubeSections.Bessel
public import CubeSections.RemainderR
@[expose] public section
noncomputable section
namespace CubeSections.Section
open Real Matrix RemainderR MeasureTheory Finset Spectrum
open scoped Matrix Matrix.Norms.Frobenius
variable {N k : ℕ} (S : Section N k)

def bMatrix := Matrix.of fun i j => ∫ z, b S.A (S.X z) i * S.X z j ∂S.law
def rotatedB := S.Vᵀ * S.bMatrix * S.V
def residual := Matrix.of S.lowError - (3:ℝ) • S.rotatedB

theorem residual_entry (i j : Fin (N-k)) :
    S.residual i j = S.lowError i j - 3*S.rotatedB i j := by
  simp [residual]

theorem sum_residual : ∑ i, ∑ j, S.residual i j ^ 2 = ‖S.residual‖^2 := by
  rw [Weighted.frobenius_sq_sum, Finset.sum_comm]

theorem low_sum :
    S.errorSum ≤ 2*‖S.residual‖^2 +
      18*∑ i ∈ S.low, ∑ j ∈ S.low, S.rotatedB i j ^ 2 := by
  have hs : (∑ i ∈ S.low, ∑ j ∈ S.low, S.residual i j ^ 2) ≤ ‖S.residual‖^2 := by
    rw [← S.sum_residual]
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
      (subset_univ S.low) (f := fun j => S.residual i j ^ 2) fun _ _ _ => sq_nonneg _).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)) _)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [S.residual_entry]
  nlinarith only [sq_nonneg (S.lowError i j - 6*S.rotatedB i j)]

theorem upper_sum (hm : S.m ≤ 1) :
    (∑ i ∈ large univ S.eigen, S.eigen i) ≤ 2*‖S.residual‖^2 +
      18*∑ i ∈ large univ S.eigen, S.rotatedB i i ^ 2 / S.eigen i := by
  have hs : (∑ i ∈ large univ S.eigen, S.residual i i ^ 2) ≤ ‖S.residual‖^2 := by
    rw [← S.sum_residual]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans ?_
    exact sum_le_sum fun i _ => single_le_sum (fun _ _ => sq_nonneg _) (mem_univ i)
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)) _)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hp : 1 < S.eigen i := (mem_filter.mp hi).2
  have hl : S.eigen i ≤ S.lowError i i := by
    simp only [lowError, ite_true]
    change S.eigen i ≤ 3*S.eigen i - 1 - S.approx i
    linarith [(le_abs_self _).trans (S.approx_le i)]
  have he : S.eigen i ^ 2 ≤ 2*S.residual i i ^ 2 + 18*S.rotatedB i i ^ 2 := by
    refine (pow_le_pow_left₀ (S.eigen_pos i).le hl 2).trans ?_
    rw [S.residual_entry]
    nlinarith only [sq_nonneg (S.lowError i i - 6*S.rotatedB i i)]
  have hd := (div_le_div_of_nonneg_right he (S.eigen_pos i).le)
  rw [sq, mul_div_cancel_right₀ _ (S.eigen_pos i).ne', add_div] at hd
  exact hd.trans (add_le_add (div_le_self (by positivity) hp.le) (by rw [mul_div_assoc]))

theorem low_of_residual {m₀ C : ℝ} (hm : S.m ≤ m₀) (h₀ : m₀ < 1/2)
    (he : ‖S.residual‖^2 ≤ C*S.m*S.δ) :
    S.LowEstimate (2*C+18*bConstant m₀) := by
  have ht := hm.trans_lt h₀
  have hb := integrable_b_sq S ht
  have hx := integrable_bX S ht
  have hxx := LinearIdentity.integrable_XX S
  have h₁ : (∑ i ∈ S.low, ∑ j ∈ S.low, S.rotatedB i j ^ 2) ≤ bConstant m₀*S.m*S.δ :=
    (Bessel.block_matrix S.V_orth hb hx hxx S.V_moment S.eigen_pos S.low
      (fun _ h => (mem_filter.mp h).2)).trans (sum_integral_b_sq S hm h₀)
  have h₂ : (∑ i ∈ large univ S.eigen, S.rotatedB i i ^ 2 / S.eigen i) ≤ bConstant m₀*S.m*S.δ :=
    (Bessel.diag_matrix S.V_orth hb hx hxx S.V_moment S.eigen_pos _).trans (sum_integral_b_sq S hm h₀)
  constructor
  · linarith only [S.upper_sum (by linarith), he, h₂]
  · linarith only [S.low_sum, he, h₁]

end CubeSections.Section

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.SpectralFrame
@[expose] public section
noncomputable section
namespace CubeSections.Section
open Matrix Finset Real Spectrum
open scoped Matrix
variable {N k : ℕ} (S : Section N k)

lemma approx_size (s : Finset (Fin (N-k))) :
    ∑ i ∈ s, S.approx i ^ 2 ≤ 9/25*S.δ := by
  have hp (i : Fin (N-k)) : (S.compressedWeights i i)^2 ≤ ∑ r, S.ρ r^2 * S.V r i^2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r => S.ρ r * S.V r i)
      (fun r => S.V r i)
    simp only [mul_pow, mul_assoc, ← sq, S.V_col_sq, mul_one] at h
    rw [S.weight_diag]
    exact h
  have hq : ∑ i, ∑ r, S.ρ r^2*S.V r i^2 ≤ S.δ := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← Finset.mul_sum, S.V_row_sq]
    exact mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (S.ρ_nonneg r))
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => sq_nonneg _)).trans
  simp only [approx, mul_pow, ← Finset.mul_sum]
  rw [show ((3:ℝ)/5)^2 = 9/25 by norm_num]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (fun i _ => hp i)).trans hq) (by norm_num)

def blockWeight (s : Finset (Fin (N-k))) (r t : Fin N) :=
  ∑ i ∈ s, S.V r i * S.V t i

lemma gram_rearrange (s : Finset (Fin (N-k))) :
    (∑ i ∈ s, ∑ j ∈ s, (S.compressedWeights i j)^2) =
      ∑ r, ∑ t, S.ρ r * S.ρ t * S.blockWeight s r t ^ 2 := by
  have he (i j : Fin (N-k)) : (S.compressedWeights i j)^2 =
      ∑ r, ∑ t, S.ρ r * S.ρ t * (S.V r i * S.V t i) * (S.V r j * S.V t j) := by
    rw [S.weight_entry, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  simp_rw [he]
  conv_lhs =>
    arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  conv_lhs =>
    arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [← Finset.mul_sum, blockWeight, sq, mul_assoc]
  rw [Finset.sum_mul]
  simp only [mul_assoc]

lemma compressed_lower (s : Finset (Fin (N-k))) :
    S.δ - ∑ i ∈ s, ∑ j ∈ s, (S.compressedWeights i j)^2 ≤
      2 * (S.m*S.δ + (sᶜ.card:ℝ)*S.m^2) := by
  have he (r : Fin N) :
      S.ρ r^2 - (∑ t, S.ρ r * S.ρ t * S.blockWeight s r t ^ 2) ≤
        2 * (S.ρ r^3 + ∑ i ∈ sᶜ, S.m^2*S.V r i^2) := by
    have hd := Finset.single_le_sum (s := univ)
      (f := fun t => S.ρ r * S.ρ t * S.blockWeight s r t ^ 2)
      (fun t _ => mul_nonneg (mul_nonneg (S.ρ_nonneg _) (S.ρ_nonneg _)) (sq_nonneg _))
      (mem_univ r)
    have hc : S.blockWeight s r r + (∑ i ∈ sᶜ, S.V r i^2) = 1-S.ρ r := by
      simp only [blockWeight, ← sq, Finset.sum_add_sum_compl, S.V_row_sq]
    have hi : S.ρ r^2 * (∑ i ∈ sᶜ, S.V r i^2) ≤ ∑ i ∈ sᶜ, S.m^2*S.V r i^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (S.ρ_nonneg r) (S.ρ_le_m r) 2) (sq_nonneg _)
    linarith only [hd, hi, congrArg (fun u => S.ρ r^2 * u) hc,
      sq_nonneg (S.ρ r * (1-S.blockWeight s r r))]
  have ht := Finset.sum_le_sum (s := univ) (fun r _ => he r)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at ht
  have hm : (∑ r, ∑ i ∈ sᶜ, S.m^2*S.V r i^2) = (sᶜ.card:ℝ)*S.m^2 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, S.V_col_sq, mul_one, Finset.sum_const, nsmul_eq_mul]
  rw [hm] at ht
  rw [S.gram_rearrange]
  exact ht.trans (mul_le_mul_of_nonneg_left (add_le_add_left S.cube_sum_le _) (by norm_num))

def low (S : Section N k) := univ.filter fun i => S.eigen i ≤ 1

def lowError (S : Section N k) (i j : Fin (N-k)) :=
  (if i = j then 3*S.eigen i - 1 else 0) - 3/5 * S.compressedWeights i j

def errorSum := ∑ i ∈ S.low, ∑ j ∈ S.low, S.lowError i j ^ 2

lemma diag_error : (∑ i ∈ S.low, (3*S.eigen i-1-S.approx i)^2) ≤ S.errorSum := by
  refine Finset.sum_le_sum fun i hi => ?_
  have h := Finset.single_le_sum (f := fun j => S.lowError i j ^ 2) (fun _ _ => sq_nonneg _) hi
  simpa only [lowError, ite_true, approx] using h

lemma omitted_count :
    ((middle univ S.eigen)ᶜ.card:ℝ) ≤ 4*S.errorSum + ∑ i ∈ large univ S.eigen, S.eigen i := by
  have hc : (middle univ S.eigen)ᶜ ⊆ small univ S.eigen ∪ large univ S.eigen := by
    intro i hi
    simp only [middle, good, mem_compl, mem_filter, mem_univ, true_and] at hi
    simp only [small, large, mem_union, mem_filter, mem_univ, true_and]
    by_cases h : S.eigen i < 1/6
    · exact Or.inl h
    · exact Or.inr (lt_of_not_ge fun he => hi ⟨le_of_not_gt h,he⟩)
  have hcard := (Finset.card_le_card hc).trans (Finset.card_union_le _ _)
  have hs := small_card_le_discrepancy (s := univ) (lam := S.eigen) (a := S.approx)
    (fun i _ => S.approx_nonneg i)
  have hl := large_card_le univ S.eigen
  have ht := S.diag_error
  unfold low at ht
  exact (show ((middle univ S.eigen)ᶜ.card:ℝ) ≤ (small univ S.eigen).card +
    ((large univ S.eigen).card:ℝ) by exact_mod_cast hcard).trans
      (add_le_add (hs.trans (by linarith)) hl)

end CubeSections.Section

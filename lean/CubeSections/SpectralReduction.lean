-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.CompressionLoss
public import CubeSections.FieldProof
@[expose] public section
noncomputable section
namespace CubeSections
open Spectrum Real Finset Matrix

namespace Section
variable {N k : ℕ} (S : Section N k)

lemma middle_compressed :
    9/25 * (∑ i ∈ middle univ S.eigen, ∑ j ∈ middle univ S.eigen,
      S.compressedWeights i j ^ 2) ≤
    (∑ i ∈ middle univ S.eigen, S.approx i ^ 2) + S.errorSum := by
  let s := middle univ S.eigen
  have hs : s ⊆ S.low := middle_subset_low _ _
  have he : (∑ i ∈ s, ∑ j ∈ s, S.lowError i j ^ 2) ≤ S.errorSum := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (f := fun i =>
      ∑ j ∈ S.low, S.lowError i j ^ 2) (fun i _ _ => sum_nonneg fun j _ => sq_nonneg _))
    exact Finset.sum_le_sum fun i _ =>
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
  apply le_trans _ (add_le_add_right he _)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum]
  have hd : S.approx i^2 = ∑ j ∈ s, if i=j then S.approx i^2 else 0 := by
    rw [Finset.sum_ite_eq, ite_eq_left (show i ∈ s from hi)]
  rw [hd, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp only [ite_true, approx]
    linarith only [sq_nonneg (S.lowError i i)]
  · simp only [lowError, ite_eq_right hij, zero_sub, neg_sq]
    exact le_of_eq (by ring)

lemma middle_missing (hm : S.m ≤ 1) :
    9/25 * S.δ - (∑ i ∈ middle univ S.eigen, S.approx i^2) ≤
      S.m*S.δ + 5*S.errorSum + ∑ i ∈ large univ S.eigen, S.eigen i := by
  let s := middle univ S.eigen
  have h0 : 0 ≤ S.m*S.δ := mul_nonneg S.m_pos.le S.δ_pos.le
  have hn : 0 ≤ (sᶜ.card : ℝ) := Nat.cast_nonneg _
  have ht : (sᶜ.card:ℝ)*S.m^2 ≤ (sᶜ.card:ℝ) :=
    mul_le_of_le_one_right hn (pow_le_one₀ S.m_pos.le hm)
  have he := S.omitted_count
  have hd := S.compressed_lower s
  unfold s at hn ht hd
  linarith only [h0, hn, ht, he, hd, S.middle_compressed]

/-- The two bounds of equation (det-low), the second in an eigenbasis. -/
structure LowEstimate (C : ℝ) : Prop where
  largeMass : ∑ i ∈ large univ S.eigen, S.eigen i ≤ C*S.m*S.δ
  lowNorm : S.errorSum ≤ C*S.m*S.δ

def detConstant (C V : ℝ) :=
  let K := 1+6*C
  Removal.delConst 0.264 (4*C) + V + (3/5 * √K + 144/25 + 22*K)

theorem determinant_low (hBL : Published.GeometricBL) {C V : ℝ} (hc : 0 ≤ C)
    (hm : S.m ≤ 1) (hl : S.LowEstimate C)
    (hv : |S.logVol - (k*log (6/π) - 3/10*S.δ)| ≤ V*S.scale) :
    |S.negLogDet - (S.D - k + 9/50*S.δ)| ≤ detConstant C V * S.scale := by
  have hv' : |Removal.volCorrection (Removal.matSectionVol S.A S.coord) (N-k) k -
      (-(0.3:ℝ)*S.δ)| ≤ V * (√S.m*S.δ) := by
    change |S.logVol - k*log (6/π) - (-(0.3:ℝ)*S.δ)| ≤ _
    rw [show S.logVol - k*log (6/π) - (-(0.3:ℝ)*S.δ) =
      S.logVol - (k*log (6/π) - 3/10*S.δ) by ring]
    exact hv
  have he := S.diag_error.trans hl.lowNorm
  have hcard : ((small univ S.eigen).card:ℝ) ≤ 4*C*(S.m*S.δ) := by
    have hu := small_card_le_discrepancy (lam := S.eigen) (s := univ) (a := S.approx)
      (fun i _ => S.approx_nonneg i)
    unfold low at he
    linarith only [he, hu]
  have hd := Removal.lowerTail_matrix Removal.midpoint S.hdim.le S.A S.rows S.coord
    S.cov_posDef (by norm_num : (0:ℝ) ≤ 0.264) (by positivity : 0 ≤ 4*C)
    (Removal.upper_volume hBL) S.ρ_le_m S.m_pos.le hm (show ∑ i, S.ρ i^2 = S.δ from rfl)
    hcard hv'
  have hscale : C*S.m*S.δ ≤ (1+6*C)*S.m*S.δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) S.m_pos.le) S.δ_pos.le
  have hmiss : 9/25*S.δ - (∑ i ∈ middle univ S.eigen, S.approx i^2) ≤
      (1+6*C)*S.m*S.δ := by
    linarith only [S.middle_missing hm, hl.lowNorm, hl.largeMass]
  rw [negLogDet, S.det_identity, ← S.trace_identity]
  have h := neg_log_prod_scaled (s := univ) (lam := S.eigen) (a := S.approx)
    (fun i _ => S.eigen_pos i) S.m_pos.le hm S.δ_pos.le (by positivity : 0 ≤ 1+6*C)
    (fun i _ => S.approx_nonneg i) (fun i _ => S.approx_le i) (S.approx_size _)
    hmiss (he.trans hscale) (hl.largeMass.trans hscale) hd
  refine h.trans (le_of_eq ?_)
  unfold detConstant scale
  ring

end Section

theorem determinant_of_low (hBL : Published.GeometricBL) {m₀ C : ℝ}
    (h₀ : 0 < m₀) (h₁ : m₀ < 1/2) (hc : 0 ≤ C)
    (h : ∀ {N k : ℕ} (S : Section N k), S.m ≤ m₀ → S.LowEstimate C) :
    Determinant m₀ := by
  obtain ⟨V,hv,hvol⟩ := volume_expansion h₀ h₁
  have hdc := Removal.delConst_nonneg (by norm_num : (0:ℝ) ≤ 0.264) (by positivity : 0 ≤ 4*C)
  refine ⟨Section.detConstant C V, by unfold Section.detConstant; dsimp only; positivity, ?_⟩
  intro N k S hm
  exact S.determinant_low hBL hc (by linarith) (h S hm) (hvol S hm)

end CubeSections

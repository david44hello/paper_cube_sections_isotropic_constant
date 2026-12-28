-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Covariance
public import CubeSections.Spectrum
@[expose] public section
noncomputable section
namespace CubeSections
open Spectrum Real Finset
namespace Section
variable {N k : ℕ} (S : Section N k)

def eigen : Fin (N-k) → ℝ := S.cov_posDef.isHermitian.eigenvalues

lemma eigen_pos (i : Fin (N-k)) : 0 < S.eigen i := S.cov_posDef.eigenvalues_pos i

lemma det_identity : ((3:ℝ) • S.cov).det = ∏ i, 3 * S.eigen i := by
  rw [Matrix.det_smul, S.cov_posDef.isHermitian.det_eq_prod_eigenvalues, Finset.prod_mul_distrib]
  simp [eigen]

lemma trace_identity : ∑ i, (1 - 3 * S.eigen i) = S.D - k := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub S.hdim.le, D,
    S.cov_posDef.isHermitian.trace_eq_sum_eigenvalues]
  change (N:ℝ) - k - 3 * ∑ i, S.eigen i = (N:ℝ) - 3 * ∑ i, S.eigen i - k
  ring

/-- Four spectral estimates in §8 that suffice for the determinant expansion.
The moment bounds are only on the indicated parts of the spectrum. -/
structure SpectralEstimates (C B : ℝ) : Prop where
  second : |moment (middle univ S.eigen) S.eigen 2 - 9/25*S.δ| ≤ C * √S.m * S.δ
  fourth : moment (univ.filter fun i => S.eigen i ≤ 1) S.eigen 4 ≤ C * S.m * S.δ
  upperTail : ∑ i ∈ large univ S.eigen, S.eigen i ≤ C * S.m * S.δ
  lowerTail : -log (∏ i ∈ small univ S.eigen, 3 * S.eigen i) ≤
    B * S.scale + (small univ S.eigen).card

theorem det_bound {C B : ℝ} (hc : 0 ≤ C) (hm : S.m ≤ 1)
    (h : S.SpectralEstimates C B) :
    |S.negLogDet - (S.D - k + 9/50*S.δ)| ≤
      (B + 23/2*C + 2*(√(9/25+C)*√C)) * S.scale := by
  have h₁ := neg_log_prod_scaled_of_moments (s := univ) (lam := S.eigen)
    (fun i _ => S.eigen_pos i) S.m_pos.le hm S.δ_pos.le hc h.second h.fourth h.upperTail h.lowerTail
  rw [← S.det_identity, S.trace_identity] at h₁
  unfold negLogDet
  refine h₁.trans (le_of_eq ?_)
  unfold scale
  ring

end Section

theorem determinant_of_spectral_estimates {m₀ C B : ℝ} (hm₀ : m₀ < 1/2)
    (hc : 0 ≤ C) (hb : 0 ≤ B)
    (h : ∀ {N k : ℕ} (S : Section N k), S.m ≤ m₀ → S.SpectralEstimates C B) :
    Determinant m₀ := by
  refine ⟨B + 23/2*C + 2*(√(9/25+C)*√C), by positivity, ?_⟩
  intro N k S hm
  exact S.det_bound hc (by linarith) (h S hm)

end CubeSections

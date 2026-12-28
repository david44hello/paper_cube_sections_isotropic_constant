-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Residual
public import CubeSections.Compress
@[expose] public section
noncomputable section
namespace CubeSections

/-- Theorem 1.4. Uniform expansion of the negative logarithm of the
intrinsic determinant, for sections with m ≤ m₀ < 1/2. -/
theorem determinant_expansion (hBL : Published.GeometricBL) {m₀ : ℝ}
    (h₀ : 0 < m₀) (h₁ : m₀ < 1/2) : Determinant m₀ :=
  determinant_of_compression (C := Compress.constant m₀) hBL h₀ h₁
    (fun S hm => Compress.compression S hm h₁)

/-- Corollary 1.5. Uniform logarithmic gap expansion with coefficient -3/175. -/
theorem gap_expansion (hBL : Published.GeometricBL) {m₀ : ℝ}
    (h₀ : 0 < m₀) (h₁ : m₀ < 1/2) : Gap m₀ :=
  gap_of_expansions (volume_expansion h₀ h₁) (inertia_expansion h₀ h₁)
    (determinant_expansion hBL h₀ h₁)

/-- Theorem 1.6. The two-sided expansion and explicit lower bound have
m ≤ m₀. The last assertion has its own conditions on m and δ/k. -/
theorem exceptional (hBL : Published.GeometricBL) (hV : Published.Vaaler)
    {m₀ : ℝ} (h₀ : 0 < m₀) (h₁ : m₀ < 1/2) : Exceptional m₀ :=
  exceptional_of_gap hBL hV h₁ (gap_expansion hBL h₀ h₁)

/-- The seven main results on central cube sections, with the two published
geometric inequalities as explicit inputs. -/
theorem results (hBL : Published.GeometricBL) (hV : Published.Vaaler) :
    Sign ∧ ∀ m₀ : ℝ, 0 < m₀ → m₀ < 1/2 →
      Volume m₀ ∧ InertiaExpansion m₀ ∧ Determinant m₀ ∧ Gap m₀ ∧ Exceptional m₀ ∧ Marginal m₀ :=
  ⟨sign hBL, fun _ h₀ h₁ =>
    ⟨volume_expansion h₀ h₁, inertia_expansion h₀ h₁, determinant_expansion hBL h₀ h₁,
     gap_expansion hBL h₀ h₁, exceptional hBL hV h₀ h₁, marginal h₀ h₁⟩⟩

/-- Proposition 8.1. For 0 < m₀ < 1/2 and m ≤ m₀, the main expansions give
an upper bound on the gap with a constant depending only on m₀. -/
theorem removal_bound (hBL : Published.GeometricBL) {m₀ : ℝ}
    (h₀ : 0 < m₀) (h₁ : m₀ < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N k : ℕ} (S : Section N k), S.m ≤ m₀ →
      S.G ≤ k*Real.log (6/Real.pi) + S.D - k + C*S.δ := by
  obtain ⟨A,ha,hv⟩ := volume_expansion h₀ h₁
  obtain ⟨B,hb,hd⟩ := determinant_expansion hBL h₀ h₁
  refine ⟨A+B, by positivity, ?_⟩
  intro N k S hm
  have hs : Real.sqrt S.m ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have ht : S.scale ≤ S.δ := mul_le_of_le_one_left S.δ_pos.le hs
  unfold Section.G
  linarith only [(abs_le.mp (hv S hm)).2, (abs_le.mp (hd S hm)).2,
    mul_le_mul_of_nonneg_left ht (add_nonneg ha hb), S.δ_pos]

end CubeSections

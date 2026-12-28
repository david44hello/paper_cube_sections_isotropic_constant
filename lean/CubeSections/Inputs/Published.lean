-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Defs
@[expose] public section
noncomputable section
open Real MeasureTheory
open scoped InnerProductSpace
namespace CubeSections.Published

/-- Vaaler's lower bound for the intrinsic measure of a central cube section. -/
def Vaaler : Prop := ∀ {N k : ℕ} (S : Section N k), (2:ℝ)^(N-k) ≤ S.vol

/-- Rank-one geometric Brascamp–Lieb with constant one
(Bennett, Carbery, Christ and Tao, Proposition 2.8).
For nonnegative measurable integrable factors the product of powers is integrable. -/
def GeometricBL : Prop :=
  ∀ {d r : ℕ} (v : Fin r → E d) (c : Fin r → ℝ),
    (∀ i, ‖v i‖ = 1) → (∀ i, 0 < c i) →
    (∀ y : E d, ∑ i, (c i * ⟪v i, y⟫_ℝ) • v i = y) →
    ∀ f : Fin r → ℝ → ℝ, (∀ i t, 0 ≤ f i t) → (∀ i, Measurable (f i)) →
    (∀ i, Integrable (f i)) →
    Integrable (fun y : E d => ∏ i, (f i ⟪v i,y⟫_ℝ) ^ c i) ∧
    (∫ y : E d, ∏ i, (f i ⟪v i,y⟫_ℝ) ^ c i) ≤ ∏ i, (∫ t, f i t) ^ c i

end CubeSections.Published

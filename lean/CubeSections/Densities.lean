-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Results
public import CubeSections.DensityCorollary
public import CubeSections.MarginalDensity
@[expose] public section
noncomputable section

namespace CubeSections
open MeasureTheory Set
open DensityCorollary (pair defect)

/-- Corollary 6.1. In the range of Theorem 1.7 all coordinate marginals
have even probability densities relative to the uniform law. The sum of
their L¹ errors obeys one bound independent of dimension and heat time. -/
theorem density_expansion {m₀ : ℝ} (h₀ : 0 < m₀) (h₁ : m₀ < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N k : ℕ} (S : Section N k), S.m ≤ m₀ →
      ∀ s : ℝ, 0 ≤ s → ∃ f : Fin N → ℝ → ℝ,
        (∀ i, IntegrableOn (f i) (Icc (-1:ℝ) 1) volume) ∧
        (∀ i, ∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), f i (-t) = f i t) ∧
        (∀ i, ∀ᵐ t ∂volume.restrict (Icc (-1:ℝ) 1), 0 ≤ f i t) ∧
        (∀ i (g : ℝ → ℝ), ContinuousOn g (Icc (-1:ℝ) 1) →
          S.tilted s (fun x => g (x i)) = pair (f i) g) ∧
        (∑ i, mean (fun t => |f i t - 1 - 5/4 * defect S s i * (1 - 3*t^2) -
          9 * S.ρ i^2 / (8*(1+3*s)^2) * (t^4 - 6/7*t^2 + 3/35)|)) ≤
          C * S.scale / (1+3*s) ^ (5/2:ℝ) := by
  obtain ⟨C,hC,h⟩ := DensityCorollary.corollary (marginal h₀ h₁)
  refine ⟨C,hC,?_⟩
  intro N k S hm s hs
  choose f hf he hn hp using MarginalDensity.exists_marginal_density S (hm.trans_lt h₁) hs
  exact ⟨f,hf,he,hn,hp,h S hm s hs f hf he hp⟩

end CubeSections

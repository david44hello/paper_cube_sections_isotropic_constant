-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Sharpness
public import CubeSections.EqualWeights
public import CubeSections.Vaaler
public import CubeSections.Densities
@[expose] public section
noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology
namespace CubeSections.Main

/- Here K is a central section of [−1,1]ᴺ of codimension 1 ≤ k < N,
n = N−k, V is its intrinsic volume and C its uniform covariance in orthonormal
coordinates. We use D = N−3 tr C and G = 2n log(1/(√12 L)) for the isotropic
constant L. The weights ρᵢ are squared normal projections of the coordinate
unit vectors, m = max ρᵢ and δ = ∑ ρᵢ². -/

/-- Theorem 1.1 and its sharpness example. For a central section with
1 ≤ k < N and m ≤ 0.006 the gap exceeds k/500. This gives the exponential
upper bound and the strict cube bound. In codimension one, equal-weight
examples with N = r+167 approach the cube bound as r tends to infinity. -/
theorem slicing :
    (∀ {N k : ℕ} (S : Section N k), S.m ≤ 0.006 →
      (k:ℝ)/500 < S.G ∧ S.G = 2 * ((N-k : ℕ) : ℝ) * log (1 / (√12 * S.isotropic)) ∧
        S.isotropic < exp (-(k:ℝ) / (1000*((N-k : ℕ) : ℝ))) / √12 ∧
        S.isotropic < 1 / √12) ∧
    (∃ S : ∀ r : ℕ, Section ((r+167)*1) 1,
      (∀ r i, (S r).ρ i = ((r+167:ℕ):ℝ)⁻¹) ∧ (∀ r, (S r).m ≤ 0.006) ∧
      Tendsto (fun r => (S r).G) atTop (𝓝 mainConstant) ∧
      Tendsto (fun r => (S r).isotropic) atTop (𝓝 (1 / √12))) := by
  constructor
  · intro N k S hm
    exact ⟨sign BL.geometric S hm, S.gap_isotropic, S.isotropic_exp hm,
      S.isotropic_strict BL.geometric hm⟩
  · choose S _ hρ hm hd using fun r : ℕ =>
      Examples.exists_equal_of_orthogonal 1 (r+167) (by decide) (by omega)
        (fun _ => 1) (by simp)
    refine ⟨S,hρ,?_,Examples.limit S hm (by simpa only [Nat.cast_one] using hd)⟩
    intro r
    rw [hm, ← one_div, div_le_iff₀ (by positivity)]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) r]

/-- Theorem 1.2. For 0 < m₀ < 1/2 and m ≤ m₀, the uniform expansion is
2 log(V/2ⁿ) = k log(6/π) − 3δ/10 + O(√m δ). -/
theorem volume {m₀ : ℝ} (h₀ : 0 < m₀) (h₁ : m₀ < 1/2) : Volume m₀ := by
  exact volume_expansion h₀ h₁

/-- Theorem 1.3. For 0 < m₀ < 1/2 and m ≤ m₀, the uniform expansion as
m tends to zero is D = N−3 tr C = 2k/5 + 18δ/175 + O(√m δ). -/
theorem inertia {m₀ : ℝ} (h₀ : 0 < m₀) (h₁ : m₀ < 1/2) : InertiaExpansion m₀ := by
  exact inertia_expansion h₀ h₁

/-- Theorem 1.4. For 0 < m₀ < 1/2 and m ≤ m₀, the negative log
determinant of three times intrinsic covariance differs from D−k+9δ/50,
where D = N−3 tr C,
by at most a constant depending only on m₀ times √m δ. -/
theorem determinant {m₀ : ℝ} (h₀ : 0 < m₀) (h₁ : m₀ < 1/2) : Determinant m₀ := by
  exact determinant_expansion BL.geometric h₀ h₁

/-- Corollary 1.5. Fix 0 < m₀ < 1/2. For m ≤ m₀ the gap G has correction
−3δ/175 with uniform error O(√m δ). For this m₀, the identity with the
isotropic constant holds for every section with 1 ≤ k < N. -/
theorem gap {m₀ : ℝ} (h₀ : 0 < m₀) (h₁ : m₀ < 1/2) :
    Gap m₀ ∧ ∀ {N k : ℕ} (S : Section N k),
      S.G = 2 * ((N-k : ℕ) : ℝ) * log (1 / (√12 * S.isotropic)) := by
  exact ⟨gap_expansion BL.geometric h₀ h₁, fun S => S.gap_isotropic⟩

/-- Theorem 1.6. For 0 < m₀ < 1/2 and m ≤ m₀, both estimates for the
gap per constraint hold. For m ≤ 1/4 and δ/k ≤ 2·10⁻⁶ the gap exceeds
k/500 independently of the choice of m₀. -/
theorem exceptional_weights {m₀ : ℝ} (h₀ : 0 < m₀) (h₁ : m₀ < 1/2) : Exceptional m₀ := by
  exact exceptional BL.geometric Vaaler.lower h₀ h₁

/-- Theorem 1.7 and Corollary 6.1. For 0 < m₀ < 1/2, m ≤ m₀ and s ≥ 0,
the weighted test estimate holds for smooth even coordinate tests with
zero uniform zeroth and second moments. The coordinate densities relative
to uniform probability exist and satisfy the summed L¹ estimate. -/
theorem marginals {m₀ : ℝ} (h₀ : 0 < m₀) (h₁ : m₀ < 1/2) :
    Marginal m₀ ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N k : ℕ} (S : Section N k), S.m ≤ m₀ →
      ∀ s : ℝ, 0 ≤ s → ∃ f : Fin N → ℝ → ℝ,
        (∀ i, IntegrableOn (f i) (Icc (-1:ℝ) 1) MeasureTheory.volume) ∧
        (∀ i, ∀ᵐ t ∂MeasureTheory.volume.restrict (Icc (-1:ℝ) 1), f i (-t) = f i t) ∧
        (∀ i, ∀ᵐ t ∂MeasureTheory.volume.restrict (Icc (-1:ℝ) 1), 0 ≤ f i t) ∧
        (∀ i (g : ℝ → ℝ), ContinuousOn g (Icc (-1:ℝ) 1) →
          S.tilted s (fun x => g (x i)) = mean (fun t => f i t * g t)) ∧
        (∑ i, mean (fun t => |f i t - 1 -
          5/4 * (1 - 3 * S.tilted s (fun x => (x i)^2)) * (1 - 3*t^2) -
          9 * S.ρ i^2 / (8*(1+3*s)^2) * (t^4 - 6/7*t^2 + 3/35)|)) ≤
          C * S.scale / (1+3*s) ^ (5/2:ℝ) := by
  exact ⟨marginal h₀ h₁, density_expansion h₀ h₁⟩

end CubeSections.Main

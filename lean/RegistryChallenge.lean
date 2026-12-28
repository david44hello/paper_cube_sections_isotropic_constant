-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Sinc
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Tactic
public import Mathlib.Topology.TietzeExtension
@[expose] public section
noncomputable section
open MeasureTheory Set Matrix Real
open scoped Matrix ContDiff
namespace CubeSections

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def cube (d : ℕ) : Set (E d) := {x | ∀ i, |x i| ≤ 1}

/-- The isometry only chooses orthonormal coordinates on the kernel. -/
structure Section (N k : ℕ) where
  hk : 0 < k
  hdim : k < N
  A : Matrix (Fin k) (Fin N) ℝ
  rows : A * Aᵀ = 1
  coord : E (N - k) ≃ₗᵢ[ℝ] LinearMap.ker A.toEuclideanLin

namespace Section
variable {N k : ℕ} (S : Section N k)

def embed (x : E (N - k)) : E N := S.coord x
def K : Set (E (N - k)) := S.embed ⁻¹' cube N
def vol := volume.real S.K

def P := S.Aᵀ * S.A
def ρ (i : Fin N) := S.P i i
def m : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr
  (Fin.pos_iff_nonempty.mp (S.hk.trans S.hdim))) S.ρ
def δ : ℝ := ∑ i, S.ρ i ^ 2

def avg (f : E N → ℝ) : ℝ := (∫ x in S.K, f (S.embed x)) / S.vol
def cov : Matrix (Fin (N-k)) (Fin (N-k)) ℝ :=
  Matrix.of (fun i j => (∫ x in S.K, x i * x j) / S.vol)
def D : ℝ := N - 3 * S.cov.trace
def logVol : ℝ := 2 * log (S.vol / 2^(N-k))
def negLogDet : ℝ := -log ((3 : ℝ) • S.cov).det
def G := S.logVol + S.negLogDet
def isotropic : ℝ := (S.cov.det / S.vol^2) ^ (1 / (2 * ((N-k : ℕ) : ℝ)) : ℝ)

def weight (s : ℝ) (x : E N) := exp (-‖S.A.toEuclideanLin x‖^2 / (2*s))
def tilted (s : ℝ) (f : E N → ℝ) : ℝ :=
  if s = 0 then S.avg f else
  (∫ x in cube N, S.weight s x * f x) / (∫ x in cube N, S.weight s x)

def t : ℝ := √(S.δ / k)
def a : ℝ := 2 / (1 - √(2*S.m))
def scale : ℝ := √S.m * S.δ
end Section

def mean (f : ℝ → ℝ) := (∫ u in (-1:ℝ)..1, f u) / 2

def IsTest (p : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ p (Icc (-1) 1) ∧ (∀ t ∈ Icc (-1:ℝ) 1, p (-t) = p t) ∧
  mean p = 0 ∧ mean (fun t => t^2 * p t) = 0

def size (p : ℝ → ℝ) :=
  (⨆ t : Icc (-1:ℝ) 1, |(1-(t:ℝ)^2)*p t|) +
    (⨆ b : Icc (-1:ℝ) 1, |∫ t in (-1:ℝ)..(b:ℝ), p t|)

def mainConstant := log (6 / π) - 3/5

/-- One constant works in all dimensions for all sections with m ≤ m₀. -/
def Uniform (m₀ : ℝ) (error : ∀ {N k : ℕ}, Section N k → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ {N k : ℕ} (S : Section N k), S.m ≤ m₀ → |error S| ≤ C * S.scale

def Sign : Prop := ∀ {N k : ℕ} (S : Section N k), S.m ≤ 0.006 → (k : ℝ)/500 < S.G

def Volume (m₀ : ℝ) := Uniform m₀ (fun {_ k} S => S.logVol - (k * log (6/π) - 3/10 * S.δ))
def InertiaExpansion (m₀ : ℝ) := Uniform m₀ (fun {_ k} S => S.D - (2/5*(k:ℝ) + 18/175*S.δ))
def Determinant (m₀ : ℝ) := Uniform m₀ (fun {_ k} S => S.negLogDet - (S.D - k + 9/50*S.δ))
def Gap (m₀ : ℝ) := Uniform m₀ (fun {_ k} S => S.G - (k * mainConstant - 3/175*S.δ))

def Exceptional (m₀ : ℝ) : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧ ∀ {N k : ℕ} (S : Section N k), S.m ≤ m₀ →
    |S.G / k - mainConstant| ≤ C * S.t^2) ∧
  (∀ {N k : ℕ} (S : Section N k), S.m ≤ m₀ →
    mainConstant - (2.25 + 3.8*S.a)*S.t - 0.9*S.a^2*S.t^2 ≤ S.G / k) ∧
  (∀ {N k : ℕ} (S : Section N k), S.m ≤ 1/4 → S.δ / k ≤ 2/1000000 →
    (k:ℝ)/500 < S.G)

def Marginal (m₀ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ {N k : ℕ} (S : Section N k), S.m ≤ m₀ →
    ∀ p : Fin N → ℝ → ℝ, (∀ i, IsTest (p i)) → ∀ s : ℝ, 0 ≤ s →
    |(∑ i, S.tilted s (fun x => p i (x i))) -
       9/(8*(1+3*s)^2) * ∑ i, S.ρ i^2 * mean (fun u => u^4 * p i u)| ≤
      C * (⨆ i, size (p i)) * S.scale / (1+3*s) ^ (5/2:ℝ)

end CubeSections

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
  sorry

/-- Theorem 1.2. For 0 < m₀ < 1/2 and m ≤ m₀, the uniform expansion is
2 log(V/2ⁿ) = k log(6/π) − 3δ/10 + O(√m δ). -/
theorem volume {m₀ : ℝ} (h₀ : 0 < m₀) (h₁ : m₀ < 1/2) : Volume m₀ := by
  sorry

/-- Theorem 1.3. For 0 < m₀ < 1/2 and m ≤ m₀, the uniform expansion as
m tends to zero is D = N−3 tr C = 2k/5 + 18δ/175 + O(√m δ). -/
theorem inertia {m₀ : ℝ} (h₀ : 0 < m₀) (h₁ : m₀ < 1/2) : InertiaExpansion m₀ := by
  sorry

/-- Theorem 1.4. For 0 < m₀ < 1/2 and m ≤ m₀, the negative log
determinant of three times intrinsic covariance differs from D−k+9δ/50,
where D = N−3 tr C,
by at most a constant depending only on m₀ times √m δ. -/
theorem determinant {m₀ : ℝ} (h₀ : 0 < m₀) (h₁ : m₀ < 1/2) : Determinant m₀ := by
  sorry

/-- Corollary 1.5. Fix 0 < m₀ < 1/2. For m ≤ m₀ the gap G has correction
−3δ/175 with uniform error O(√m δ). For this m₀, the identity with the
isotropic constant holds for every section with 1 ≤ k < N. -/
theorem gap {m₀ : ℝ} (h₀ : 0 < m₀) (h₁ : m₀ < 1/2) :
    Gap m₀ ∧ ∀ {N k : ℕ} (S : Section N k),
      S.G = 2 * ((N-k : ℕ) : ℝ) * log (1 / (√12 * S.isotropic)) := by
  sorry

/-- Theorem 1.6. For 0 < m₀ < 1/2 and m ≤ m₀, both estimates for the
gap per constraint hold. For m ≤ 1/4 and δ/k ≤ 2·10⁻⁶ the gap exceeds
k/500 independently of the choice of m₀. -/
theorem exceptional_weights {m₀ : ℝ} (h₀ : 0 < m₀) (h₁ : m₀ < 1/2) : Exceptional m₀ := by
  sorry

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
  sorry

end CubeSections.Main

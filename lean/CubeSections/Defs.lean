-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Analysis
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

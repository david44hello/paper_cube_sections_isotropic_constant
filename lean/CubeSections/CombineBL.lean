-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.Geometry
public import CubeSections.FirstBL
public import CubeSections.SecondBL
public import CubeSections.GaussianEnergy

/-! The Gaussian moment estimate immediately preceding (energy-jensen) in §4. -/

@[expose] public section
noncomputable section
namespace CubeSections.CombineBL

open Matrix MeasureTheory Real Filter
open scoped Matrix RealInnerProductSpace

variable {N k : ℕ} (S : Section N k) (v : Fin N → ℝ → ℝ) (β : ℝ)

def b (z : E (N-k)) : Fin k → ℝ :=
  (S.A * Tangent.W (Tangent.weight (S.X z))) *ᵥ (fun i => v i (S.X z i))

def Z (z : E (N-k)) : ℝ :=
  let U := Tangent.U S.A (Tangent.weight (S.X z))
  (π / β) ^ ((k : ℝ) / 2) * (√U.det)⁻¹ *
    exp ((b S v z ⬝ᵥ U⁻¹ *ᵥ b S v z) / (4 * β))

def kernel (z : E (N-k)) (θ : E k) : ℝ :=
  exp (θ.ofLp ⬝ᵥ b S v z -
    β * (θ.ofLp ⬝ᵥ Tangent.U S.A (Tangent.weight (S.X z)) *ᵥ θ.ofLp))

theorem kernel_eq (z : E (N-k)) (θ : E k) :
    kernel S v β z θ = exp (∑ i, (1 - S.X z i ^ 2) *
      (⟪SecondBL.col S i, θ⟫ * v i (S.X z i) - β * ⟪SecondBL.col S i, θ⟫ ^ 2)) := by
  simp only [SecondBL.inner_col]
  exact congrArg Real.exp (FirstBL.exponent_eq_sum S.A (Tangent.weight (S.X z))
    (fun i => v i (S.X z i)) β θ.ofLp)

/-- Measurability before applying Tonelli, with no continuity assumption on v. -/
theorem measurable_kernel (hv : ∀ i, Measurable (v i)) :
    Measurable (Function.uncurry (kernel S v β)) := by
  have hx (i : Fin N) : Measurable (fun p : E (N-k) × E k => S.X p.1 i) :=
    ((measurable_pi_apply i).comp S.measurable_X).comp measurable_fst
  have hy (i : Fin N) : Measurable (fun p : E (N-k) × E k => v i (S.X p.1 i)) :=
    (hv i).comp (hx i)
  have ht (i : Fin N) : Measurable (fun p : E (N-k) × E k => ⟪SecondBL.col S i, p.2⟫) :=
    (continuous_const.inner continuous_snd).measurable
  change Measurable (fun p : E (N-k) × E k => kernel S v β p.1 p.2)
  simp only [kernel_eq]
  fun_prop

theorem integrable_kernel (hv : ∀ i, Measurable (v i)) (hb : ∀ i u, |v i u| ≤ |u|)
    (θ : E k) : Integrable (fun z => kernel S v β z θ) S.law := by
  simp only [kernel_eq]
  exact FirstBL.integrable_energy S v hv hb β (fun i => ⟪SecondBL.col S i, θ⟫)

/-- Gaussian evaluation on the full-measure set where every weight is positive. -/
theorem integral_kernel_ae (hβ : 0 < β) :
    (fun z => ∫ θ, kernel S v β z θ) =ᵐ[S.law] Z S v β := by
  filter_upwards [S.ae_open] with z hz
  exact GaussianEnergy.integral_gaussian_energy (Tangent.open_cube_posDef S.rows hz)
    hβ (b S v z)

theorem Z_pos_ae (hβ : 0 < β) : ∀ᵐ z ∂S.law, 0 < Z S v β z := by
  filter_upwards [S.ae_open] with z hz
  have hd := (Tangent.open_cube_posDef S.rows hz).det_pos
  unfold Z
  dsimp only
  positivity

/-- The first BL estimate in the notation of the second BL estimate. -/
theorem integral_kernel_le (hBL : Published.GeometricBL) (hm : S.m < 1)
    (hv : ∀ i, Measurable (v i)) (ho : ∀ i u, v i (-u) = -v i u)
    (hb : ∀ i u, |v i u| ≤ |u|) (θ : E k) :
    (∫ z, kernel S v β z θ ∂S.law) ≤
      (2:ℝ)^(N-k) / S.vol * exp ((k:ℝ)/2) *
        SecondBL.product S (fun i => FirstBL.F (1-S.ρ i) β) θ := by
  simp only [kernel_eq, SecondBL.product]
  exact FirstBL.energy_first S hBL hm v hv ho hb β (fun i => ⟪SecondBL.col S i, θ⟫)

variable {β} {J : ℝ}

/-- Tonelli and the Gaussian evaluation give both finiteness and the moment
bound. In fact the argument works for every m < 1. -/
theorem gaussian_moment_of_lt_one (hBL : Published.GeometricBL) (hm : S.m < 1)
    (hv : ∀ i, Measurable (v i)) (ho : ∀ i u, v i (-u) = -v i u)
    (hb : ∀ i u, |v i u| ≤ |u|) (hβ : 0 < β) (hJ : 0 < J)
    (hint : ∀ i, 0 < S.ρ i →
      Integrable (SecondBL.scaled S (fun j => FirstBL.F (1-S.ρ j) β) i))
    (hbound : ∀ i, 0 < S.ρ i →
      (∫ t, SecondBL.scaled S (fun j => FirstBL.F (1-S.ρ j) β) i t) ≤ J) :
    Integrable (Z S v β) S.law ∧
      (∫ z, Z S v β z ∂S.law) ≤ (2:ℝ)^(N-k) / S.vol * exp ((k:ℝ)/2) * J^k := by
  let F := fun i => FirstBL.F (1-S.ρ i) β
  have hf : ∀ i t, 0 ≤ F i t := fun i => FirstBL.F_nonneg _ _
  have hmeas : ∀ i, Measurable (F i) := fun i => FirstBL.F_measurable _ _
  have h0 : ∀ i, F i 0 = 1 := fun i => FirstBL.F_zero _ _
  have hg := measurable_kernel S v β hv
  have hn : ∀ z θ, 0 ≤ kernel S v β z θ := fun _ _ => (exp_pos _).le
  have hsec := ae_of_all volume (integrable_kernel S v β hv hb)
  have hdom := ae_of_all volume (integral_kernel_le S v β hBL hm hv ho hb)
  have hj := SecondBL.joint_integrable S F hBL hf hmeas h0 hint hg hn hsec hdom
  have he := integral_kernel_ae S v β hβ
  refine ⟨hj.integral_prod_left.congr he, ?_⟩
  rw [← integral_congr_ae he, integral_integral_swap hj]
  exact SecondBL.integral_expectation_le S F hBL hf hmeas h0 hint hg hn hdom
    (mul_nonneg (div_nonneg (by positivity) S.vol_pos.le) (exp_pos _).le) hJ hbound

/-- The moment bound in §4 immediately before (energy-jensen). -/
theorem gaussian_moment (hBL : Published.GeometricBL) (hm : S.m ≤ 1/2)
    (hv : ∀ i, Measurable (v i)) (ho : ∀ i u, v i (-u) = -v i u)
    (hb : ∀ i u, |v i u| ≤ |u|) (hβ : 0 < β) (hJ : 0 < J)
    (hint : ∀ i, 0 < S.ρ i →
      Integrable (SecondBL.scaled S (fun j => FirstBL.F (1-S.ρ j) β) i))
    (hbound : ∀ i, 0 < S.ρ i →
      (∫ t, SecondBL.scaled S (fun j => FirstBL.F (1-S.ρ j) β) i t) ≤ J) :
    Integrable (Z S v β) S.law ∧
      (∫ z, Z S v β z ∂S.law) ≤ (2:ℝ)^(N-k) / S.vol * exp ((k:ℝ)/2) * J^k :=
  gaussian_moment_of_lt_one S v hBL (hm.trans_lt (by norm_num)) hv ho hb hβ hJ hint hbound

end CubeSections.CombineBL

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeSections.TestExtension
public import CubeSections.Tilt
@[expose] public section
noncomputable section
open MeasureTheory Set Matrix Filter
open scoped Matrix ContDiff
namespace CubeSections
namespace Primitives
open Tangent
variable {N k : ℕ} (S : Section N k)

theorem coordinate_divergence {q : Tests N} (hq : ∀ i, ContDiffOn ℝ 1 (q i) I)
    (hi : IntegrableOn (fun z => divField S.A q (S.frame z)) (domain S.frame)) :
    expect S.frame (divField S.A q) = 0 := by
  choose g hg he hd using fun i => extend_interval (hq i)
  let V : (Fin N → ℝ) → Fin N → ℝ := fun x i => g i (x i)
  have hv : ContDiff ℝ 1 V := contDiff_pi.mpr fun i =>
    (hg i).comp (contDiff_apply ℝ (fun _ : Fin N => ℝ) i)
  have hr := mixedField_integrable S.A S.frame (q := q) (fun i => (hq i).continuousOn)
  have hv' : ∀ z, IsUnit (U S.A (weight z)) → ContDiffAt ℝ 1 V z :=
    fun _ _ => hv.contDiffAt
  have hμ : (volume S.K)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr
    ((measureReal_ne_zero_iff S.compact.measure_lt_top.ne).mp S.vol_pos.ne')
  have hL (z : E (N-k)) :
      L S.A (weight (S.X z)) *ᵥ S.X z =
        (fun i => ell S.A (S.frame z) i * S.X z i) := by
    funext i
    rw [L, mulVec_diagonal]
    rfl
  have heq (z : E (N-k)) (hz : ∀ i, |S.X z i| < 1) :
      V (S.X z) = (fun i => q i (S.X z i)) :=
    funext fun i => he i (abs_le.mp (hz i).le)
  have hz : (∫ z, divField S.A q (S.frame z) ∂S.law) = 0 := by
    apply COne.integral_div_of_test S hv' (hi.smul_measure hμ) (hr.smul_measure hμ)
    · filter_upwards [S.ae_open] with z hx
      have hu := (open_cube_posDef S.rows hx).isUnit
      let D := diagonal (fun i => derivWithin (q i) I (S.X z i))
      have hdv (i j : Fin N) :
          HasDerivAt (fun t => V (coordLine (S.X z) i t) j) (D i j) 0 := by
        have he' := (hd j _ (abs_le.mp (hx j).le)).comp_of_eq 0 (hasDerivAt_coordLine (S.X z) i j)
          (by simp)
        by_cases hij : i = j
        · subst j
          simpa only [D, diagonal_apply_eq, Matrix.one_apply_eq, mul_one, V, Function.comp_apply] using! he'
        · simpa only [D, diagonal_apply_ne _ hij, Matrix.one_apply_ne hij, mul_zero, V, Function.comp_apply] using! he'
      rw [coordDiv_field hu hdv, fieldDiv_eq (S.X_ker z), heq z hx, hL]
      simp only [D, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rfl
    · filter_upwards [S.ae_open] with z hx
      rw [Cutoff.cross, Cutoff.first, hL, field, heq z hx]
      rfl
  rw [S.law_integral] at hz
  exact hz

theorem div_primitives_zero {q : Tests N} (hp : ∀ i, IsTest (q i)) :
    expect S.frame (divField S.A (u ∘ q)) = 0 := by
  have hc (i) : ContDiffOn ℝ 1 (q i) I := (hp i).1.of_le (by simp)
  exact coordinate_divergence S (fun i => quotient_c1 (hc i))
    (divField_integrable S.A S.frame hc (fun i => (hp i).2.1)
      (fun i => (hp i).2.2.1) (fun i => (hp i).2.2.2))

def OddEstimate (m₀ C : ℝ) : Prop :=
  ∀ {N k : ℕ} (S : Section N k), S.m ≤ m₀ → ∀ q : Tests N,
    (∀ i, ContDiffOn ℝ ∞ (q i) I) → (∀ i t, t ∈ I → q i (-t) = -q i t) →
    (∀ i t, t ∈ I → |fieldDeriv (q i) t| ≤ 1) →
    |expect S.frame (oddField S.A q)| ≤ C * S.scale

def EvenEstimate (m₀ C : ℝ) : Prop :=
  ∀ {N k : ℕ} (S : Section N k), S.m ≤ m₀ → ∀ q : Tests N,
    (∀ i, ContDiffOn ℝ ∞ (q i) I) → (∀ i t, t ∈ I → q i (-t) = q i t) →
    (∀ i t, t ∈ I → |fieldDeriv (q i) t| ≤ 1) →
    (∀ i, avg (fun t => w t * q i t) = 0) →
    |expect S.frame (evenField S.A q) - (-9/4) * evenMain S.A q| ≤ C * S.scale

theorem zero_estimate {m₀ Co Ce : ℝ} (ho : OddEstimate m₀ Co) (he : EvenEstimate m₀ Ce) :
    Tilt.ZeroEstimate m₀ (Co + 2*Ce) := by
  intro N k S hm p hp
  exact marginal_zero (A := S.A) (X := S.frame) (q := p) (Co := Co) (Ce := Ce)
    (S.hk.trans S.hdim) (fun i => (hp i).1) (fun i => (hp i).2.1)
    (fun i => (hp i).2.2.1) (fun i => (hp i).2.2.2) (div_primitives_zero S hp)
    (ho S hm _) (he S hm _)

end Primitives
end CubeSections
